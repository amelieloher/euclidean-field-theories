module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Coefficient comparison
L5263. Two scalar approximations to one mean on a common measure
can be compared at the calibrating moment whenever that mean has positive norm.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobRadialBounds

/-- Compare two coefficients against the same reference on a fixed probability space. -/
theorem coefficient_difference {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞}
    {X Y : Ω → E} {a b δ ε₁ ε₂ : ℝ}
    (hp : 1 ≤ p) (hX : MemLp X p μ) (hY : MemLp Y p μ)
    (hδ : 0 < δ) (hlower : δ ≤ lpNorm X p μ)
    (h₁ : lpNorm (Y - a • X) p μ ≤ ε₁)
    (h₂ : lpNorm (Y - b • X) p μ ≤ ε₂) :
    |a - b| ≤ (ε₁ + ε₂) / δ := by
  have heq : (a-b) • X = (Y - b • X) - (Y - a • X) := by
    rw [sub_smul]
    abel
  have hB : MemLp (Y - b • X) p μ := hY.sub (hX.const_smul _)
  have h := (lpNorm_sub_le (g := Y - a • X) hB hp).trans (add_le_add h₂ h₁)
  rw [← heq, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs] at h
  apply (le_div_iff₀ hδ).2
  linarith only [h, mul_le_mul_of_nonneg_left hlower (abs_nonneg (a-b))]

/-- A length concentrated near one bounds the norm of the vector from below. -/
theorem lpNorm_mean_lower {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    {f : Ω → E} {ε : ℝ} (hp : 1 ≤ p) (hf : MemLp f p μ)
    (hε : lpNorm (fun q => ‖f q‖-1) p μ ≤ ε) :
    1-ε ≤ lpNorm f p μ := by
  have heq : (fun _ : Ω => (1:ℝ)) = (fun q => ‖f q‖) - (fun q => ‖f q‖-1) := by
    funext q
    simp
  have h := lpNorm_sub_le (g := fun q => ‖f q‖-1) hf.norm hp
  rw [← heq, lpNorm_const (ne_of_gt (zero_lt_one.trans_le hp))
    (IsProbabilityMeasure.ne_zero μ), lpNorm_norm hf.aestronglyMeasurable] at h
  simp at h
  linarith

end SigmaModel.MobRadialBounds
