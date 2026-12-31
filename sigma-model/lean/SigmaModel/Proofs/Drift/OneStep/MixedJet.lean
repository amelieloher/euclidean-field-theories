module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Mixed input derivatives for `DriftMapOneStepBounds`

L2341 and L2418. Polarization turns bounds for derivatives on lines into
mixed bounds, with one factor of the size of each variation.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem polarization_two (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hSym : ∀ x y, A x y = A y x) (x y : E) :
    4 * A x y = A (x + y) (x + y) - A (x - y) (x - y) := by
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [hSym y x]
  ring

/-- A quadratic bound in a seminorm controls the symmetric mixed derivative. -/
theorem mixed_second_bound (p : Seminorm ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hSym : ∀ x y, A x y = A y x) {C : ℝ} (hC : 0 ≤ C)
    (hDiag : ∀ x, |A x x| ≤ C * (p x) ^ 2)
    {x y : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : p x ≤ a) (hy : p y ≤ b) :
    |A x y| ≤ 2 * C * a * b := by
  let u := a⁻¹ • x
  let v := b⁻¹ • y
  have hu : p u ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    exact inv_mul_le_one_of_le₀ hx ha.le
  have hv : p v ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hb]
    exact inv_mul_le_one_of_le₀ hy hb.le
  have hplus : p (u + v) ≤ 2 := (map_add_le_add p u v).trans (by linarith)
  have hminus : p (u - v) ≤ 2 := (map_sub_le_add p u v).trans (by linarith)
  have hc₁ := (hDiag (u + v)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg p _) hplus 2) hC)
  have hc₂ := (hDiag (u - v)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg p _) hminus 2) hC)
  have h := abs_sub (A (u + v) (u + v)) (A (u - v) (u - v))
  rw [← polarization_two A hSym, abs_mul, abs_of_pos (by norm_num : 0 < (4 : ℝ))] at h
  have hsmall : |A u v| ≤ 2 * C := by nlinarith
  have hx' : a • u = x := by simp [u, smul_smul, ha.ne']
  have hy' : b • v = y := by simp [v, smul_smul, hb.ne']
  rw [← hx', ← hy']
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  calc
    _ ≤ b * (a * (2 * C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall ha.le) hb.le
    _ = _ := by ring

/-- A bound on second derivatives of all lines controls the change of the
first derivative in a fixed direction. -/
theorem first_derivative_change (p : Seminorm ℝ E) (f : E → ℝ) (x y v : E)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b)
    (hx : p (y - x) ≤ a) (hv : p v ≤ b)
    (hSmooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • (y - x)))
    (hDiag : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u,
      |fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) u u| ≤ C * p u ^ 2) :
    |fderiv ℝ f y v - fderiv ℝ f x v| ≤ 2 * C * a * b := by
  let γ (t : ℝ) := x + t • (y - x)
  let q (t : ℝ) := fderiv ℝ f (γ t) v
  let q' (t : ℝ) := fderiv ℝ (fderiv ℝ f) (γ t) (y - x) v
  have hdγ (t : ℝ) : HasDerivAt γ (y - x) t := by
    simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hdq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt q (q' t) t := by
    let A := ContinuousLinearMap.apply ℝ ℝ v
    have hf : DifferentiableAt ℝ (fderiv ℝ f) (γ t) :=
      ((hSmooth t ht).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have h := hf.hasFDerivAt.comp_hasDerivAt t (hdγ t)
    exact A.hasFDerivAt.comp_hasDerivAt t h
  have hbnd (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖q' t‖ ≤ 2 * C * a * b := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hSym := (hSmooth t ht').isSymmSndFDerivAt
      (show minSmoothness ℝ 2 ≤ 2 by simp)
    rw [Real.norm_eq_abs]
    exact mixed_second_bound p _ hSym hC (hDiag t ht') ha hb hx hv
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hdq t ht).hasDerivWithinAt) hbnd
  simpa [q, γ, Real.norm_eq_abs] using h


end

end SigmaModel.DriftMapOneStepBounds
