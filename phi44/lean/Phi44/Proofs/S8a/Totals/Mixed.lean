module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.Totals.Periodize
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.MassDerivative
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Mixed derivative of the mass second moment

The profile bound controls both terms in the derivative of the Gram matrix
at paper line 1758. The sum at mesh `1 / ℓ_m` contributes `ℓ_m^4`, which
cancels the two profile factors and the prefactor of the Gram matrix.
-/

open Filter Topology
open scoped Matrix

namespace Phi44.Proofs.Totals

private theorem profile_kernel_sum {s N : ℕ} [NeZero s] [NeZero N]
    {c : ℝ} (hc : 0 < c) (y : TorusSite N) :
    (∑ x : TorusSite (s * N), Real.exp (-c * torusDist x (scaleSite s (0 : TorusSite N)) / s) *
      Real.exp (-c * torusDist x (scaleSite s y) / s)) ≤
      (2 * (1 + (c / 4)⁻¹)) ^ 4 * (s : ℝ) ^ 4 *
        Real.exp (-(c / 4) * torusDist1 0 y) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  let a := scaleSite s (0 : TorusSite N)
  let z := scaleSite s y
  have hdot (x : TorusSite (s * N)) :
      -(c / 4) * torusDist1 0 y + -(c / 4) * torusDist1 a x / s ≥
      -c * torusDist x a / s + -c * torusDist x z / s := by
    have htri := torusDist1_triangle a x z
    have hscale : torusDist1 a z = s * torusDist1 0 y := torusDist1_scaleSite 0 y
    rw [hscale, torusDist1_symm a x] at htri
    have htri' : (s : ℝ) * torusDist1 0 y ≤ torusDist1 x a + torusDist1 x z := by
      exact_mod_cast htri
    have ha := torusDist1_le_two_dist x a
    have hz := torusDist1_le_two_dist x z
    rw [torusDist1_symm a x]
    have hlin : (s : ℝ) * torusDist1 0 y + torusDist1 x a ≤
        4 * torusDist x a + 4 * torusDist x z := by
      linarith only [htri', ha, hz, Real.sqrt_nonneg (∑ k, ((cdist (x k) (z k) : ℕ) : ℝ) ^ 2)]
    rw [← add_div, ge_iff_le, div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    have hh := mul_le_mul_of_nonneg_left hlin (show 0 ≤ c / 4 by positivity)
    linarith only [hh]
  change (∑ x, Real.exp (-c * torusDist x a / s) * Real.exp (-c * torusDist x z / s)) ≤ _
  calc
    _ ≤ ∑ x, Real.exp (-(c / 4) * torusDist1 0 y) *
        Real.exp (-(c / 4) * torusDist1 a x / s) := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hdot x)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm _ (Real.exp (-(c / 4) * torusDist1 0 y))]
      exact mul_le_mul_of_nonneg_left
        (levels_sum_exp_dist1_mesh (c / 4) s (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)) a) (Real.exp_nonneg _)

private theorem weight_le_dist1_sq {N : ℕ} [NeZero N] (y : TorusSite N) :
    firstCoordSq y ≤ (torusDist1 0 y : ℝ) ^ 2 := by
  rw [torusDist1_symm]
  have h := Finset.single_le_sum (f := fun i : Fin 4 => cdist (y i) 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
  have hs : (y 0).valMinAbs.natAbs ≤ torusDist1 y 0 := by
    simpa only [Pi.zero_apply, cdist_eq_valMinAbs, sub_zero, torusDist1] using h
  have hr : ((y 0).valMinAbs.natAbs : ℝ) ≤ torusDist1 y 0 := by exact_mod_cast hs
  unfold firstCoordSq
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [← Int.cast_abs, Int.abs_eq_natAbs]) 2

private theorem moment_bound {N : ℕ} [NeZero N] {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hf : ∀ y, |F 0 y| ≤ B * Real.exp (-a * torusDist1 0 y)) :
    |secondMoment F| ≤ B * ((8 / a ^ 2) * (2 * (1 - Real.exp (-(a / 2)))⁻¹) ^ 4) := by
  classical
  unfold secondMoment
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y : TorusSite N, (B * (8 / a ^ 2)) * Real.exp (-(a / 2) * torusDist1 0 y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hw : 0 ≤ firstCoordSq y := sq_nonneg _
      rw [abs_mul, abs_of_nonneg hw]
      calc
        _ ≤ (torusDist1 0 y : ℝ) ^ 2 * (B * Real.exp (-a * torusDist1 0 y)) :=
          mul_le_mul (weight_le_dist1_sq y) (hf y) (abs_nonneg _) (sq_nonneg _)
        _ = B * ((torusDist1 0 y : ℝ) ^ 2 * Real.exp (-a * torusDist1 0 y)) := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (sq_mul_exp_le ha (Nat.cast_nonneg _)) hB
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (levels_sum_exp_dist1 (a / 2) (by positivity) 0) (by positivity)) hB

private theorem gram_entry {s N : ℕ} [NeZero s] [NeZero N] {c C ν : ℝ} (hc : 0 < c) (hC : 0 < C)
    (J : ℝ → Matrix (TorusSite (s * N)) (TorusSite N) ℝ)
    (hd : ∀ x y, DifferentiableAt ℝ (fun u => J u x y) ν)
    (hJ : ∀ x y, |J ν x y| + |deriv (fun u => J u x y) ν| ≤
      C * (s : ℝ)⁻¹ * Real.exp (-c * torusDist x (scaleSite s y) / s))
    (y : TorusSite N) :
    let G := fun u => (((s : ℝ) ^ 2)⁻¹) * ((J u)ᵀ * J u) 0 y
    HasDerivAt G (deriv G ν) ν ∧
      |deriv G ν| ≤ (2 * C ^ 2 * (2 * (1 + (c / 4)⁻¹)) ^ 4) *
        Real.exp (-(c / 4) * torusDist1 0 y) := by
  classical
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  let G := fun u => (((s : ℝ) ^ 2)⁻¹) * ((J u)ᵀ * J u) 0 y
  let D := fun x => deriv (fun u => J u x 0) ν * J ν x y +
    J ν x 0 * deriv (fun u => J u x y) ν
  let E := fun (x : TorusSite (s * N)) (z : TorusSite N) => Real.exp (-c * torusDist x (scaleSite s z) / s)
  have hD : HasDerivAt G (((s : ℝ) ^ 2)⁻¹ * ∑ x, D x) ν := by
    unfold G
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply HasDerivAt.const_mul
    exact HasDerivAt.fun_sum fun x _ => ((hd x 0).hasDerivAt).mul ((hd x y).hasDerivAt)
  have hterm (x : TorusSite (s * N)) :
      |D x| ≤ (2 * (C * (s : ℝ)⁻¹) ^ 2) * (E x 0 * E x y) := by
    have hj₁ z := (le_add_of_nonneg_right (abs_nonneg _)).trans (hJ x z)
    have hj₂ z := (le_add_of_nonneg_left (abs_nonneg _)).trans (hJ x z)
    unfold D
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    have h₁ := mul_le_mul (hj₂ 0) (hj₁ y) (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (hj₁ 0) (hj₂ y) (abs_nonneg _) (by positivity)
    exact (add_le_add h₁ h₂).trans_eq (by dsimp only [E]; ring)
  refine ⟨hD.differentiableAt.hasDerivAt, ?_⟩
  rw [hD.deriv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((s : ℝ) ^ 2)⁻¹)]
  calc
    _ ≤ ((s : ℝ) ^ 2)⁻¹ * ∑ x, (2 * (C * (s : ℝ)⁻¹) ^ 2) * (E x 0 * E x y) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => hterm x)) (by positivity)
    _ ≤ ((s : ℝ) ^ 2)⁻¹ * ((2 * (C * (s : ℝ)⁻¹) ^ 2) *
        ((2 * (1 + (c / 4)⁻¹)) ^ 4 * (s : ℝ) ^ 4 * Real.exp (-(c / 4) * torusDist1 0 y))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (profile_kernel_sum hc y) (by positivity)) (by positivity)
    _ = _ := by field_simp [hs.ne']

/-- The uniform mass second-moment bound and differentiability in stiffness. -/
public theorem mass_moment_bounds {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {c C ν t : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hν : 0 < ν) (ht : 0 < t)
    (hd : ∀ (x : TorusSite (b ^ m * N)) (y : TorusSite N),
      DifferentiableAt ℝ (fun u => condMean b 0 m N u t x y) ν)
    (hp : ∀ (x : TorusSite (b ^ m * N)) (y : TorusSite N),
      |condMean b 0 m N ν t x y| + |deriv (fun u => condMean b 0 m N u t x y) ν| ≤
        C * ((b : ℝ) ^ m)⁻¹ *
          Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m))
    (hdec : ∀ y : TorusSite N, |refInvDerivT b m N ν t 0 y| ≤ C * Real.exp (-c * torusDist 0 y)) :
    DifferentiableAt ℝ (fun u => secondMoment (refInvDerivT b m N u t)) ν ∧
      |secondMoment (refInvDerivT b m N ν t)| +
        |deriv (fun u => secondMoment (refInvDerivT b m N u t)) ν| ≤
      (C + 2 * C ^ 2 * (2 * (1 + (c / 4)⁻¹)) ^ 4) *
        ((8 / (c / 4) ^ 2) * (2 * (1 - Real.exp (-((c / 4) / 2)))⁻¹) ^ 4) := by
  classical
  let J := fun u => condMean b 0 m N u t
  let G := fun (y : TorusSite N) (u : ℝ) =>
    (((b ^ m : ℕ) : ℝ) ^ 2)⁻¹ * ((J u)ᵀ * J u) 0 y
  let A := 2 * C ^ 2 * (2 * (1 + (c / 4)⁻¹)) ^ 4
  have hG (y : TorusSite N) : HasDerivAt (G y) (deriv (G y) ν) ν ∧
      |deriv (G y) ν| ≤ A * Real.exp (-(c / 4) * torusDist1 0 y) :=
    gram_entry (s := b ^ m) hc hC J hd (by simpa only [Nat.cast_pow] using hp) y
  have hident (y : TorusSite N) :
      G y =ᶠ[𝓝 ν] fun u => refInvDerivT b m N u t 0 y := by
    filter_upwards [isOpen_Ioi.mem_nhds hν] with u hu
    change 0 < u at hu
    exact (by simpa only [G, J, Nat.cast_pow, refInvDerivT, Matrix.of_apply] using
      (refPrecision_hasDerivAt_mass b m N u t hu ht 0 y).deriv.symm)
  let F : Matrix (TorusSite N) (TorusSite N) ℝ := Matrix.of fun _ y => deriv (G y) ν
  have H (y : TorusSite N) :
      HasDerivAt (fun u => refInvDerivT b m N u t 0 y) (F 0 y) ν :=
    (hG y).1.congr_of_eventuallyEq (hident y).symm
  have Hmom : HasDerivAt (fun u => secondMoment (refInvDerivT b m N u t)) (secondMoment F) ν :=
    HasDerivAt.fun_sum fun y _ => (H y).const_mul (firstCoordSq y)
  have hc' : 0 < c / 4 := by positivity
  have hd' (y : TorusSite N) :
      |refInvDerivT b m N ν t 0 y| ≤ C * Real.exp (-(c / 4) * torusDist1 0 y) := by
    refine (hdec y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    have h := torusDist1_le_two_dist (0 : TorusSite N) y
    have hh := mul_le_mul_of_nonneg_left h hc'.le
    have hn := Real.sqrt_nonneg (∑ k, ((cdist ((0 : TorusSite N) k) (y k) : ℕ) : ℝ) ^ 2)
    change 0 ≤ torusDist 0 y at hn
    have hn' := mul_nonneg hc.le hn
    linarith only [hh, hn']
  refine ⟨Hmom.differentiableAt, ?_⟩
  rw [Hmom.deriv, add_mul]
  exact add_le_add (moment_bound hc' hC.le _ hd') (moment_bound hc' (by positivity) F
    (fun y => (hG y).2))

end Phi44.Proofs.Totals
