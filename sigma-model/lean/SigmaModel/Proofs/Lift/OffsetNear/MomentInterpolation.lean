module

public import SigmaModel.Statements.Bg.Lp.LpTools
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Moment interpolation by integration by parts, for the near offset estimate L4100–L4104. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftOffsetNear

/-- On a probability space the first absolute moment is at most the square-root of the
second moment. -/
theorem integral_abs_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, |f x| ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hmem (p : ℝ≥0∞) : MemLp f p μ :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x => by simpa using hB x)
  have h := eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := μ) (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (hmem 1),
    MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (hmem 2)] at h
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, ENNReal.toReal_ofNat,
    Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp h

/-- One weighted adjoint identity, with uniformly bounded derivative and adjoint factor,
recovers a small first absolute moment of the derivative. -/
theorem moment_of_adjoint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f g a : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (ha : Measurable a) {B C : ℝ} (hB : ∀ x, |g x| ≤ B)
    (hA : ∀ x, |a x| ≤ C)
    (hF : Integrable f μ)
    (he : (∫ x, g x ^ 2 ∂μ) = ∫ x, f x * a x ∂μ) :
    (∫ x, |g x| ∂μ) ≤ Real.sqrt (C * ∫ x, |f x| ∂μ) := by
  apply (integral_abs_le_sqrt_sq μ hg hB).trans
  apply Real.sqrt_le_sqrt
  rw [he, ← integral_const_mul]
  have hbound (x : Ω) : f x * a x ≤ C * |f x| := by
    calc
      _ ≤ |f x * a x| := le_abs_self _
      _ = |f x| * |a x| := abs_mul _ _
      _ ≤ |f x| * C := mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)
      _ = _ := mul_comm _ _
  apply integral_mono
  · apply Integrable.mono' (hF.norm.mul_const C) ((hf.mul ha).aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change |f x * a x| ≤ |f x| * C
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)
  · exact hF.norm.const_mul C
  · exact hbound

/-- A first absolute moment and a pointwise bound control any higher finite moment. -/
theorem eLpNorm_of_integral_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {q B δ : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hpoint : ∀ x, |f x| ≤ B) (hsmall : (∫ x, |f x| ∂μ) ≤ δ) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ((B ^ (q - 1) * δ) ^ q⁻¹) := by
  have hq' : 0 < q := by linarith
  have hmem : MemLp f (ENNReal.ofReal q) μ :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x => by simpa using hpoint x)
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simp [hq']) (by simp) hmem,
    ENNReal.toReal_ofReal hq'.le]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
    (inv_nonneg.mpr hq'.le)
  calc
    _ ≤ ∫ x, (B ^ (q - 1)) * |f x| ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
        (hmem.integrable (by simpa using ENNReal.ofReal_le_ofReal hq) |>.norm.const_mul _)
      exact ae_of_all _ fun x => by
        change ‖f x‖ ^ q ≤ B ^ (q - 1) * ‖f x‖
        simp only [Real.norm_eq_abs]
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add' (abs_nonneg _) (by positivity), Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hpoint x) (by linarith)) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hB _)

end SigmaModel.LiftOffsetNear
