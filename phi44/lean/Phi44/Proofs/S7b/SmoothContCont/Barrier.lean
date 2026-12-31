module

public import Phi44.Proofs.S7b.Transfer.Scalar
import Phi44.Proofs.S7b.HsInv.Coercivity
import Phi44.Proofs.S7b.Gibbs.Moments
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Polynomial barriers for the transfer equations at paper lines 1588–1599. -/

open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

open TransferRegularity

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The quadratic weight, with a radius chosen independently of the field. -/
@[expose] public def quadraticWeight (R : ℝ) (z : X → ℝ) : ℝ :=
  R + ∑ i, z i ^ 2

omit [DecidableEq X] in
public theorem quadraticWeight_smooth (R : ℝ) : ContDiff ℝ ∞ (quadraticWeight R : (X → ℝ) → ℝ) :=
  contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2)

omit [Fintype X] in
private theorem partial_apply (x i : X) (z : X → ℝ) :
    sitePartial x (fun y : X → ℝ => y i) z = if i = x then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) i) z _ = _
  rw [ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

private theorem partial_weight (R : ℝ) (x : X) :
    sitePartial x (quadraticWeight R) = fun z : X → ℝ => 2 * z x := by
  funext z
  have hx (i : X) : ContDiff ℝ ∞ (fun t : X → ℝ => t i) := contDiff_apply ℝ ℝ i
  have hsq (i : X) :
      fderiv ℝ (fun t : X → ℝ => t i ^ 2) z (Pi.single x 1) =
        if i = x then 2 * z i else 0 := by
    change sitePartial x (fun t : X → ℝ => t i ^ 2) z = _
    rw [show (fun t : X → ℝ => t i ^ 2) = (fun t => t i * t i) by simp [pow_two],
      hs_sitePartial_mul (hx i) (hx i)]
    dsimp only
    rw [partial_apply]
    split <;> ring
  unfold sitePartial quadraticWeight
  rw [fderiv_const_add, fderiv_fun_sum (fun i _ => ((hx i).pow 2).differentiable (by simp) z)]
  simp only [sum_apply, hsq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem partial_const_mul {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (x : X) :
    sitePartial x (fun z => a * f z) = fun z => a * sitePartial x f z := by
  funext z
  rw [hs_sitePartial_mul contDiff_const hf]
  simp [sitePartial]

private theorem partial_pow {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) :
    sitePartial x (fun z => f z ^ n) =
      fun z => n * f z ^ (n - 1) * sitePartial x f z := by
  funext z
  simpa only [sitePartial, smul_apply, smul_eq_mul, nsmul_eq_mul] using
    congrArg (fun L : (X → ℝ) →L[ℝ] ℝ => L (Pi.single x 1))
      (((hf.differentiable (by simp) z).hasFDerivAt.pow n).fderiv)

private theorem partial_power_weight (R : ℝ) (m : ℕ) (x : X) :
    sitePartial x (fun z : X → ℝ => quadraticWeight R z ^ (m + 1)) =
      fun z => 2 * (m + 1 : ℕ) * quadraticWeight R z ^ m * z x := by
  rw [partial_pow (quadraticWeight_smooth R), partial_weight]
  funext z
  simp only [Nat.add_sub_cancel]
  ring

private theorem partial2_power_weight (R : ℝ) (m : ℕ) (x : X) (z : X → ℝ) :
    sitePartial x (sitePartial x (fun t : X → ℝ => quadraticWeight R t ^ (m + 2))) z =
      2 * (m + 2 : ℕ) * quadraticWeight R z ^ (m + 1) +
        4 * (m + 2 : ℕ) * (m + 1 : ℕ) * quadraticWeight R z ^ m * z x ^ 2 := by
  rw [show m + 2 = m + 1 + 1 from rfl, partial_power_weight,
    hs_sitePartial_mul (contDiff_const.mul ((quadraticWeight_smooth R).pow (m + 1)))
      (contDiff_apply ℝ ℝ x)]
  dsimp only
  rw [partial_const_mul ((quadraticWeight_smooth R).pow (m + 1)), partial_power_weight]
  simp only [partial_apply, eq_self, ite_true]
  push_cast
  ring

private theorem secondDirectional {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (z d : X → ℝ) :
    fderiv ℝ (fderiv ℝ W) z d d =
      ∑ i, ∑ j, d i * sitePartial i (sitePartial j W) z * d j := by
  have hd : (∑ i, d i • (Pi.single i (1 : ℝ)) : X → ℝ) = d := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  nth_rw 1 2 [← hd]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum, gibbs_secondPartial hW]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Uniform convexity bounds the radial drift below in terms of its value at zero. -/
public theorem radial_drift_bound {W : (X → ℝ) → ℝ} {c D : ℝ}
    (hW : ContDiff ℝ ∞ W) (hH : HessianGE c W) (hc : 0 < c)
    (hD : ∀ i, |sitePartial i W 0| ≤ D) (z : X → ℝ) :
    -(Fintype.card X * (D ^ 2 / (4 * c))) ≤ ∑ i, sitePartial i W z * z i := by
  let A := c * ∑ i, z i ^ 2
  let g := fun t : ℝ => fderiv ℝ W (t • z) z - A * t
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ (fderiv ℝ W) (t • z) z z - A) t := by
    have hl : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa using (hasDerivAt_id t).smul_const z
    have hd := (hW.fderiv_right (m := 1) (by simp)).differentiable (by simp) (t • z)
    let L := ContinuousLinearMap.apply ℝ ℝ z
    have h := L.hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hl)
    exact h.sub (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul A)
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt) fun t => by
    rw [(hg t).deriv, secondDirectional (hW.of_le (by simp))]
    exact sub_nonneg.mpr (hH (t • z) z)
  have hline := hmono (show (0 : ℝ) ≤ 1 by norm_num)
  simp only [g, zero_smul, one_smul, mul_zero, sub_zero, mul_one] at hline
  have hcoord (t : X → ℝ) : fderiv ℝ W t z = ∑ i, sitePartial i W t * z i := by
    nth_rw 1 [pi_eq_sum_univ' z]
    simp only [sitePartial, map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hcoord 0, hcoord z] at hline
  have hsum : -(Fintype.card X * (D ^ 2 / (4 * c))) ≤ A + ∑ i, sitePartial i W 0 * z i := by
    rw [show -(Fintype.card X * (D ^ 2 / (4 * c))) = ∑ _i : X, -(D ^ 2 / (4 * c)) by simp]
    dsimp only [A]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp' : -(sitePartial i W 0 * z i) ≤ D * |z i| := by
      calc
        -(sitePartial i W 0 * z i) ≤ |sitePartial i W 0 * z i| := neg_le_abs _
        _ ≤ D * |z i| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hD i) (abs_nonneg _)
    have hq : -(D ^ 2 / (4 * c)) ≤ c * z i ^ 2 - D * |z i| := by
      apply le_of_mul_le_mul_right _ (show 0 < 4 * c by positivity)
      rw [neg_mul, div_mul_cancel₀ _ (show 4 * c ≠ 0 by positivity)]
      rw [← sq_abs (z i)]
      nlinarith only [sq_nonneg (2 * c * |z i| - D)]
    linarith only [hp', hq]
  linarith only [hline, hsum]

/-- For sufficiently large radius, the diffusion costs at most half the
coercivity on a nonnegative power of the quadratic weight. -/
public theorem polynomial_barrier {W : (X → ℝ) → ℝ} {c D : ℝ}
    (hc : 0 < c) (hDrift : ∀ z, -D ≤ ∑ i, sitePartial i W z * z i) (hD : 0 ≤ D)
    (N : ℕ) :
    let R : ℝ := 1 + 2 * (2 * N * (Fintype.card X + 2 * N + D)) / c
    ∀ z, (c / 2) * quadraticWeight R z ^ N ≤
        scalarGenerator W (fun t => quadraticWeight R t ^ N) z + c * quadraticWeight R z ^ N := by
  let B : ℝ := 2 * N * (Fintype.card X + 2 * N + D)
  let R : ℝ := 1 + 2 * B / c
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  intro _ z
  let q := quadraticWeight R z
  have hqR : R ≤ q := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hq : 0 ≤ q := zero_le_one.trans (hR.trans hqR)
  have hq' : ∑ i, z i ^ 2 ≤ q := le_add_of_nonneg_left (zero_le_one.trans hR)
  have hBR : B ≤ (c / 2) * q := by
    have he : c * (2 * B / c) = 2 * B := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']
    have h := mul_le_mul_of_nonneg_left hqR hc.le
    dsimp only [R] at h
    rw [mul_add, mul_one, he] at h
    linarith only [h, hc]
  have hconst : scalarGenerator W (fun _ => 1) z = 0 := by
    have hp (i : X) : sitePartial i (fun _ : X → ℝ => (1 : ℝ)) = fun _ => 0 := by
      funext t; simp [sitePartial]
    simp [scalarGenerator, hp, sitePartial]
  have hmain :
      -(B * q ^ (N - 1)) ≤ scalarGenerator W (fun t => quadraticWeight R t ^ N) z := by
    cases N with
    | zero => simp [B, hconst]
    | succ m =>
      have hfirst :
          (∑ i, sitePartial i W z * sitePartial i (fun t => quadraticWeight R t ^ (m + 1)) z) =
            (2 * (m + 1 : ℕ) * q ^ m) * ∑ i, sitePartial i W z * z i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [partial_power_weight]; ring
      have hsecond :
          ∑ i, sitePartial i (sitePartial i (fun t => quadraticWeight R t ^ (m + 1))) z ≤
            (2 * (m + 1 : ℕ) * q ^ m) * (Fintype.card X + 2 * (m + 1 : ℕ)) := by
        cases m with
        | zero =>
          simp only [Nat.zero_add, pow_one, pow_zero, Nat.cast_one, mul_one, partial_weight,
            partial_const_mul (contDiff_apply ℝ ℝ _), partial_apply, eq_self, ite_true, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          nlinarith only [show (0 : ℝ) ≤ Fintype.card X by positivity]
        | succ m =>
          simp only [show m + 1 + 1 = m + 2 from rfl, partial2_power_weight,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          change (Fintype.card X : ℝ) * (2 * (m + 2 : ℕ) * q ^ (m + 1)) +
              (4 * (m + 2 : ℕ) * (m + 1 : ℕ) * q ^ m) * (∑ i, z i ^ 2) ≤ _
          calc
            _ ≤ (Fintype.card X : ℝ) * (2 * (m + 2 : ℕ) * q ^ (m + 1)) +
                (4 * (m + 2 : ℕ) * (m + 1 : ℕ) * q ^ m) * q :=
              add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hq'
                (show 0 ≤ (4 * (m + 2 : ℕ) * (m + 1 : ℕ) * q ^ m) by positivity))
            _ ≤ _ := by
              rw [pow_succ q m]
              push_cast
              have hh := mul_nonneg (show 0 ≤ q ^ m * q by positivity)
                (show 0 ≤ 4 * ((m : ℝ) + 2) by positivity)
              nlinarith only [hh]
      rw [scalarGenerator, Finset.sum_sub_distrib, hfirst]
      have h := mul_le_mul_of_nonneg_left (hDrift z)
        (show 0 ≤ 2 * (m + 1 : ℕ) * q ^ m by positivity)
      dsimp only [B]
      rw [Nat.succ_sub_one]
      linarith only [h, hsecond]
  cases N with
  | zero =>
    simp only [pow_zero, hconst, zero_add, mul_one]
    linarith only [hc]
  | succ m =>
    have h := mul_le_mul_of_nonneg_right hBR (pow_nonneg hq m)
    have ht : (c / 2) * q ^ (m + 1) = ((c / 2) * q) * q ^ m := by rw [pow_succ]; ring
    change (c / 2) * q ^ (m + 1) ≤ _ + c * q ^ (m + 1)
    rw [Nat.succ_sub_one] at hmain
    linarith only [h, ht, hmain]

end Phi44.Proofs.SmoothContCont
