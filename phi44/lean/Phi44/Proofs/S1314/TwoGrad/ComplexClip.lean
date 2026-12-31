module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth clipping of a complex test

The clipping in Step 2 can be smooth while agreeing with the
original test up to the clipping threshold. Its derivative bound
is independent of that threshold.
-/

open Filter Metric
open scoped ContDiff

namespace Phi44.Proofs.TwoGrad

private noncomputable def clipBump : ContDiffBump (0 : ℂ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def unitComplexClip (x : ℂ) : ℂ := clipBump x • x

private theorem unitComplexClip_smooth : ContDiff ℝ ∞ unitComplexClip :=
  clipBump.contDiff.smul contDiff_id

private theorem unitComplexClip_compact : HasCompactSupport unitComplexClip :=
  clipBump.hasCompactSupport.smul_right

private theorem unitComplexClip_le (x : ℂ) : ‖unitComplexClip x‖ ≤ ‖x‖ := by
  rw [unitComplexClip, norm_smul, Real.norm_of_nonneg clipBump.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) clipBump.le_one

private theorem unitComplexClip_bound (x : ℂ) : ‖unitComplexClip x‖ ≤ 2 := by
  by_cases hx : ‖x‖ ≤ 2
  · exact (unitComplexClip_le x).trans hx
  · have hzero : clipBump x = 0 := clipBump.zero_of_le_dist (by
      change 2 ≤ dist x 0
      simpa only [dist_zero_right] using (le_of_not_ge hx))
    simp [unitComplexClip, hzero]

/-- A scaled smooth clipping with a uniform operator bound on its
derivative and with the pointwise bounds needed for Step 2. -/
public theorem exists_smooth_complex_clip :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a > (0 : ℝ), ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ x, ‖x‖ ≤ a → f x = x) ∧ (∀ x, ‖f x‖ ≤ ‖x‖) ∧
      (∀ x, ‖x - f x‖ ≤ ‖x‖) ∧ (∀ x, ‖f x‖ ≤ 2 * a) ∧
      (∀ x, x.im = 0 → (f x).im = 0) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := unitComplexClip_smooth.continuous_fderiv (by simp)
    |>.bounded_above_of_compact_support (unitComplexClip_compact.fderiv (𝕜 := ℝ))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun a ha => ?_⟩
  let f (x : ℂ) := a • unitComplexClip (a⁻¹ • x)
  have hc : ContDiff ℝ ∞ (fun x : ℂ => a⁻¹ • x) := contDiff_id.const_smul _
  have hform (x : ℂ) : f x = clipBump (a⁻¹ • x) • x := by
    change a • (clipBump (a⁻¹ • x) • (a⁻¹ • x)) = _
    rw [smul_smul, smul_smul, mul_comm a, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  refine ⟨f, (unitComplexClip_smooth.comp hc).const_smul a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hball : a⁻¹ • x ∈ closedBall (0 : ℂ) clipBump.rIn := by
      change dist (a⁻¹ • x) 0 ≤ 1
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, div_le_one ha]
      exact hx
    rw [hform, clipBump.one_of_mem_closedBall hball, one_smul]
  · intro x
    rw [hform, norm_smul, Real.norm_of_nonneg clipBump.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) clipBump.le_one
  · intro x
    have he : x - f x = (1 - clipBump (a⁻¹ • x)) • x := by
      rw [hform, sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr clipBump.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 clipBump.nonneg)
  · intro x
    rw [show f x = a • unitComplexClip (a⁻¹ • x) from rfl, norm_smul, Real.norm_of_nonneg ha.le, mul_comm 2 a]
    exact mul_le_mul_of_nonneg_left (unitComplexClip_bound _) ha.le
  · intro x hx
    simp [hform, Complex.real_smul, hx]
  · intro x
    have hd := ((unitComplexClip_smooth.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul a⁻¹)).const_smul a
    change HasFDerivAt f _ x at hd
    rw [hd.fderiv]
    have he : a • (fderiv ℝ unitComplexClip (a⁻¹ • x)).comp
        (a⁻¹ • ContinuousLinearMap.id ℝ ℂ) = fderiv ℝ unitComplexClip (a⁻¹ • x) := by
      ext z
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    change ‖a • (fderiv ℝ unitComplexClip (a⁻¹ • x)).comp
      (a⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖ ≤ C
    rw [he]
    exact hC _

end Phi44.Proofs.TwoGrad
