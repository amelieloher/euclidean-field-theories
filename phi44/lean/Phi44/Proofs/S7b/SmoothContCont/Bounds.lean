module

public import Phi44.Proofs.S7b.SmoothContCont.Barrier
import Phi44.Proofs.S7b.SmoothContCont.Comparison
import Phi44.Proofs.S7b.HsWb
import Phi44.Proofs.S7b.Gibbs
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Pointwise polynomial estimates for the classical tensor equations
at paper lines 1588–1599. -/

open MeasureTheory
open scoped ContDiff ENNReal

namespace Phi44.Proofs.SmoothContCont

open TransferRegularity

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private theorem hessian_slot_ge {W : (X → ℝ) → ℝ} {c : ℝ} (hW : HessianGE c W)
    (y : X → ℝ) (v : (Fin k → X) → ℝ) (j : Fin k) :
    c * ∑ I, v I ^ 2 ≤
      ∑ I, ∑ x, v I * sitePartial (I j) (sitePartial x W) y * v (Function.update I j x) := by
  let e := Equiv.funSplitAt j X
  have hj (a : X) (r : {i // i ≠ j} → X) : (e.symm (a, r)) j = a := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have hu (a b : X) (r : {i // i ≠ j} → X) :
      Function.update (e.symm (a, r)) j b = e.symm (b, r) := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [Function.update_self, hj]
    · rw [Function.update_of_ne hi]
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hi]
  rw [← e.symm.sum_comp (fun I => v I ^ 2), ← e.symm.sum_comp (fun I =>
    ∑ x, v I * sitePartial (I j) (sitePartial x W) y * v (Function.update I j x))]
  simp only [Fintype.sum_prod_type, hj, hu]
  rw [Finset.sum_comm (f := fun a r => v (e.symm (a, r)) ^ 2),
    Finset.sum_comm (f := fun a r => ∑ x, v (e.symm (a, r)) *
      sitePartial a (sitePartial x W) y * v (e.symm (x, r))), Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => hW y fun a => v (e.symm (a, r))

private theorem hessian_tensor_ge {W : (X → ℝ) → ℝ} {c : ℝ} (hW : HessianGE c W)
    (y : X → ℝ) (v : (Fin k → X) → ℝ) :
    (k * c) * ∑ I, v I ^ 2 ≤
      ∑ I, v I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
        v (Function.update I j x)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j : Fin k, c * ∑ I, v I ^ 2 := by simp [mul_assoc, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      simpa only [Finset.mul_sum, mul_assoc] using hessian_slot_ge hW y v j

private theorem hessian_matrix_apply (W : (X → ℝ) → ℝ)
    (u : (Fin k → X) → ℝ) (z : X → ℝ) (I : Fin k → X) :
    (∑ J, (∑ j, ∑ x, if Function.update I j x = J then
      sitePartial (I j) (sitePartial x W) z else 0) * u J) =
        ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) z * u (Function.update I j x) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

public theorem polynomial_exp_bound (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ N ≤ ((N.factorial : ℝ) * Real.exp 1) * Real.exp r := by
  have hf : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (1 + r) (show 0 ≤ 1 + r by positivity) N)
  simpa only [Real.exp_add, mul_assoc, mul_comm, mul_left_comm] using hp

omit [DecidableEq X] in
/-- Polynomial envelopes are integrable at every positive integer exponent. -/
public theorem memLp_polynomial {μ : Measure (X → ℝ)} {f : (X → ℝ) → ℝ}
    (hexp : ∀ a : ℝ, Integrable (fun z : X → ℝ => Real.exp (a * ‖z‖)) μ)
    (hf : AEStronglyMeasurable f μ) (p : ℕ) (hp : 0 < p)
    {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) :
    MemLp f p μ := by
  rw [← integrable_norm_rpow_iff hf (by simpa using hp.ne') (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  let K := C * ((N.factorial : ℝ) * Real.exp 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply ((hexp p).const_mul (K ^ p)).mono' ((hf.norm.pow p)) (ae_of_all _ fun z => ?_)
  change ‖‖f z‖ ^ p‖ ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  calc
    ‖f z‖ ^ p ≤ (K * Real.exp ‖z‖) ^ p := pow_le_pow_left₀ (norm_nonneg _)
      ((hb z).trans (show C * (1 + ‖z‖) ^ N ≤ K * Real.exp ‖z‖ from by
        dsimp only [K]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (polynomial_exp_bound N _ (norm_nonneg _)) hC)) p
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]

private theorem classical_memLp_four
    (hinv : HSInverse.ExistsUnique.Stmt) (hgibbs : GibbsLaw.ExpMoments.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ} {c : ℝ}
    (hc : 0 < c) (hW : HasBoundedHigherDerivs W) (hH : HessianGE c W)
    (hk : 0 < k) {u F : (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ I, ContDiff ℝ ∞ fun z => u z I)
    (hL : ∀ I, MemLp (fun z => u z I) 2 (gibbsLaw W))
    (hF₂ : ∀ I, MemLp (fun z => F z I) 2 (gibbsLaw W))
    (hF₄ : ∀ I, MemLp (fun z => F z I) 4 (gibbsLaw W))
    (hEq : ∀ z I, hsOperator W u z I = F z I) :
    ∀ I, MemLp (fun z => u z I) 4 (gibbsLaw W) := by
  have hw := (hsInverseOfClassical X W c hc hW.hasPolyHigherDerivs hH).2 k F u
    (fun I => (hu I).of_le (by simp)) hL hF₂ hEq
  have ht := (hsInverseWeightedBound_of hinv hgibbs X W c c (fun _ _ => 0)
    hc hc hW hH (fun _ => rfl) (fun _ z f => by simpa using hH z f)).2
    k hk 4 (by norm_num) F u hF₂ hF₄ hw
  intro I
  apply (ht I).trans_lt
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.sum_lt_top.mpr
  intro J _
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF₄ J).eLpNorm_lt_top

omit [Fintype X] [DecidableEq X] in
private theorem sq_memLp_two {μ : Measure (X → ℝ)} {f : (X → ℝ) → ℝ}
    (h : MemLp f 4 μ) : MemLp (fun z => f z ^ 2) 2 μ := by
  apply (memLp_two_iff_integrable_sq (h.aestronglyMeasurable.pow 2)).mpr
  change Integrable (fun z => (f z ^ 2) ^ 2) μ
  simpa only [← pow_mul, show 2 * 2 = 4 from rfl, Real.norm_eq_abs, show
    ∀ x : ℝ, |x| ^ 4 = x ^ 4 by intro x; rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      pow_mul, sq_abs]] using h.integrable_norm_pow (p := 4) (by decide)

omit [DecidableEq X] in
private theorem norm_sq_le_weight (z : X → ℝ) : ‖z‖ ^ 2 ≤ quadraticWeight 0 z := by
  have hs : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖z‖ ≤ Real.sqrt (∑ i, z i ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))
  simpa only [quadraticWeight, zero_add, Real.sq_sqrt hs] using
    pow_le_pow_left₀ (norm_nonneg z) hn 2

omit [DecidableEq X] in
private theorem weight_le (R : ℝ) (hR : 0 ≤ R) (z : X → ℝ) :
    quadraticWeight R z ≤ (R + Fintype.card X) * (1 + ‖z‖) ^ 2 := by
  have hs : ∑ i, z i ^ 2 ≤ (Fintype.card X : ℝ) * ‖z‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : X, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (z i), ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
      _ = _ := by simp
  have hq : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith only [norm_nonneg z, sq_nonneg ‖z‖]
  have hr : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by nlinarith only [norm_nonneg z]
  unfold quadraticWeight
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hR hq)
    (hs.trans (mul_le_mul_of_nonneg_left hr (by positivity)))

/-- A common quadratic radius yields a pointwise estimate for every classical
tensor field with square-integrable entries and polynomial forcing. -/
public theorem tensor_polynomial_bound
    (hinv : HSInverse.ExistsUnique.Stmt) (hgibbs : GibbsLaw.ExpMoments.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] {c D : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W : (X → ℝ) → ℝ}, HasBoundedHigherDerivs W →
      HessianGE c W → (∀ z, -D ≤ ∑ i, sitePartial i W z * z i) →
      ∀ {u F : (X → ℝ) → (Fin k → X) → ℝ} {A : ℝ}, 0 ≤ A →
      (∀ I, ContDiff ℝ ∞ fun z => u z I) →
      (∀ I, Continuous fun z => F z I) →
      (∀ I, MemLp (fun z => u z I) 2 (gibbsLaw W)) →
      (∀ z I, hsOperator W u z I = F z I) →
      (∀ z I, ‖F z I‖ ≤ A * (1 + ‖z‖) ^ N) →
      ∀ z I, ‖u z I‖ ≤ C * A * (1 + ‖z‖) ^ (2 * N) := by
  -- Use the explicit radius in the scalar comparison, independent of W and u.
  let R : ℝ := 1 + 2 * (2 * (2 * N : ℕ) * (Fintype.card X + 2 * (2 * N : ℕ) + D)) / c
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  let L : ℝ := Real.sqrt (2 * c⁻¹ ^ 2 * Fintype.card (Fin k → X) * (2 : ℝ) ^ (2 * N))
  refine ⟨L * (R + Fintype.card X) ^ N, by positivity, ?_⟩
  intro W hW hH hDrift u F A hA hu hF hL hEq hForce
  obtain ⟨hρ, _, hexp⟩ := hgibbs X W c hc (hW.contDiff.of_le (by simp)) hH
  have hF₂ I := memLp_polynomial hexp (hF I).aestronglyMeasurable 2 (by decide) hA N
    (fun z => hForce z I)
  have hF₄ I := memLp_polynomial hexp (hF I).aestronglyMeasurable 4 (by decide) hA N
    (fun z => hForce z I)
  have h₄ := classical_memLp_four hinv hgibbs hc hW hH hk hu hL hF₂ hF₄ hEq
  have hsq := memLp_finsetSum (μ := gibbsLaw W) Finset.univ fun I _ => sq_memLp_two (h₄ I)
  let B : (X → ℝ) → ℝ := fun z => (L * A) ^ 2 * quadraticWeight R z ^ (2 * N)
  have hBL : MemLp B 2 (gibbsLaw W) := by
    refine memLp_polynomial hexp
      ((continuous_const.mul ((quadraticWeight_smooth R).continuous.pow _)).aestronglyMeasurable)
      2 (by decide) (C := (L * A) ^ 2 * (R + Fintype.card X) ^ (2 * N)) (by positivity)
      (2 * (2 * N)) fun z => ?_
    have hq : 0 ≤ quadraticWeight R z := add_nonneg (zero_le_one.trans hR)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg (by dsimp [B]; positivity), mul_assoc]
    change (L * A) ^ 2 * quadraticWeight R z ^ (2 * N) ≤ _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [pow_mul (1 + ‖z‖) 2 (2 * N), ← mul_pow]
    exact pow_le_pow_left₀ hq (weight_le R (zero_le_one.trans hR) z) _
  have hLS (z : X → ℝ) :
      c⁻¹ * (∑ I, F z I ^ 2) ≤ (c / 2) * B z := by
    let q := quadraticWeight R z
    have hq : 1 ≤ q := hR.trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hnorm := norm_sq_le_weight z
    have hr : 1 + ‖z‖ ≤ 2 * q := by
      dsimp only [q, quadraticWeight] at hq hnorm ⊢
      rw [zero_add] at hnorm
      nlinarith only [hnorm, hR, sq_nonneg (‖z‖ - 1)]
    have hf (I : Fin k → X) : F z I ^ 2 ≤ (A * (2 * q) ^ N) ^ 2 := by
      rw [← sq_abs (F z I)]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      exact (hForce z I).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hr N) hA)
    have hsum : ∑ I, F z I ^ 2 ≤ Fintype.card (Fin k → X) * (A * (2 * q) ^ N) ^ 2 := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (fun I _ => hf I) : ∑ I, F z I ^ 2 ≤ ∑ _I, (A * (2 * q) ^ N) ^ 2)
    apply (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)).trans_eq
    change _ = (c / 2) * ((L * A) ^ 2 * q ^ (2 * N))
    rw [mul_pow L, Real.sq_sqrt (by positivity : 0 ≤
      2 * c⁻¹ ^ 2 * Fintype.card (Fin k → X) * (2 : ℝ) ^ (2 * N)),
      mul_pow A, ← pow_mul, Nat.mul_comm N 2, mul_pow]
    have hi : c * c⁻¹ ^ 2 = c⁻¹ := by
      rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    ring_nf
    linear_combination -(A ^ 2 * (Fintype.card (Fin k → X) : ℝ) * 2 ^ (N * 2) * q ^ (N * 2)) * hi
  have hd (z : X → ℝ) : (c / 2) * B z ≤ scalarGenerator W B z + c * B z := by
    let f : (X → ℝ) → ℝ := fun t => quadraticWeight R t ^ (2 * N)
    have hf : ContDiff ℝ ∞ f := (quadraticWeight_smooth R).pow _
    have hmul {g : (X → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (i : X) :
        sitePartial i (fun t => (L * A) ^ 2 * g t) = fun t => (L * A) ^ 2 * sitePartial i g t := by
      funext t
      rw [hs_sitePartial_mul contDiff_const hg]
      simp [sitePartial]
    have he : scalarGenerator W B z = (L * A) ^ 2 * scalarGenerator W f z := by
      change scalarGenerator W (fun t => (L * A) ^ 2 * f t) z = _
      simp only [scalarGenerator, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmul hf i, hmul (contDiff_sitePartial i hf) i]
      ring
    rw [he]
    change (c / 2) * ((L * A) ^ 2 * f z) ≤ _
    have hb := mul_le_mul_of_nonneg_left (polynomial_barrier hc hDrift hD (2 * N) z)
      (sq_nonneg (L * A))
    change (L * A) ^ 2 * ((c / 2) * f z) ≤
      (L * A) ^ 2 * (scalarGenerator W f z + c * f z) at hb
    dsimp only [B, f] at hb ⊢
    linarith only [hb]
  classical
  let M (z : X → ℝ) (I J : Fin k → X) :=
    ∑ j, ∑ x, if Function.update I j x = J then sitePartial (I j) (sitePartial x W) z else 0
  have hM (z : X → ℝ) (I : Fin k → X) :
      ∑ J, M z I J * u z J =
        ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) z * u z (Function.update I j x) :=
    hessian_matrix_apply W (u z) z I
  have hsys (z : X → ℝ) :
      c * ∑ I, u z I ^ 2 ≤ ∑ I, u z I * ∑ J, M z I J * u z J := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkc : c ≤ k * c := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hc.le
    refine (mul_le_mul_of_nonneg_right hkc (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    simpa only [hM] using hessian_tensor_ge hH z (u z)
  have hcB := column_sq_barrier (A := M) (u := fun I z => u z I) (F := fun I z => F z I)
    hρ hW.contDiff hc hu hsq hsys (fun z I => by rw [hM]; exact hEq z I)
    (contDiff_const.mul ((quadraticWeight_smooth R).pow _)) hBL (fun z => (hLS z).trans (hd z))
  intro z I
  let q := quadraticWeight R z
  have hq : 0 ≤ q := add_nonneg (zero_le_one.trans hR)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hLA : 0 ≤ L * A := by dsimp [L]; positivity
  have hn : ‖u z I‖ ≤ L * A * q ^ N := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    have hb := (Finset.single_le_sum (fun J _ => sq_nonneg (u z J)) (Finset.mem_univ I)).trans (hcB z)
    refine (Real.sqrt_le_sqrt hb).trans_eq ?_
    change Real.sqrt ((L * A) ^ 2 * q ^ (2 * N)) = _
    rw [Nat.mul_comm 2 N, pow_mul q N 2, ← mul_pow, Real.sqrt_sq (by positivity)]
  refine hn.trans ?_
  calc
    _ ≤ L * A * (((R + Fintype.card X) * (1 + ‖z‖) ^ 2) ^ N) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (weight_le R (zero_le_one.trans hR) z) N) hLA
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end Phi44.Proofs.SmoothContCont
