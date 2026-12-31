module

public import SigmaModel.Statements.Entropy.Exterior

/-! Normalized density domination for EntropyExteriorProductRatio, P2:L5319–5324. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.EntropyExterior

theorem normalized_density_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (c : ℝ≥0∞)
    (hf0 : (∫⁻ x, f x ∂μ) ≠ 0) (hft : (∫⁻ x, f x ∂μ) ≠ ∞)
    (hg0 : (∫⁻ x, g x ∂μ) ≠ 0) (hgt : (∫⁻ x, g x ∂μ) ≠ ∞)
    (h : ∀ x y, f x * g y ≤ c * g x * f y) :
    normalize (μ.withDensity f) ≤ c • normalize (μ.withDensity g) := by
  let F := ∫⁻ x, f x ∂μ
  let G := ∫⁻ x, g x ∂μ
  simp only [normalize, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hG : Measurable (G⁻¹ • g) := measurable_const.smul hg
  rw [← withDensity_smul _ hf, ← withDensity_smul _ hg, ← withDensity_smul _ hG]
  apply withDensity_mono
  filter_upwards [] with x
  change F⁻¹ * f x ≤ c * (G⁻¹ * g x)
  have he : f x * G ≤ (c * g x) * F := by
    change f x * (∫⁻ y, g y ∂μ) ≤ (c * g x) * (∫⁻ y, f y ∂μ)
    rw [← lintegral_const_mul _ hg, ← lintegral_const_mul _ hf]
    exact lintegral_mono (h x)
  calc
    F⁻¹ * f x = (F⁻¹ * G⁻¹) * (f x * G) := by
      rw [show (F⁻¹ * G⁻¹) * (f x * G) = F⁻¹ * f x * (G⁻¹ * G) by ac_rfl,
        ENNReal.inv_mul_cancel hg0 hgt, mul_one]
    _ ≤ (F⁻¹ * G⁻¹) * ((c * g x) * F) := mul_le_mul_right he _
    _ = c * (G⁻¹ * g x) := by
      rw [show (F⁻¹ * G⁻¹) * ((c * g x) * F) = c * (G⁻¹ * g x) * (F⁻¹ * F) by ac_rfl,
        ENNReal.inv_mul_cancel hf0 hft, mul_one]

end SigmaModel.EntropyExterior
