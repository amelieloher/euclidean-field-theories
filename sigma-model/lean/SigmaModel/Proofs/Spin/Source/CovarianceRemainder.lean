module

public import SigmaModel.Proofs.Spin.Source.TiltMean

/-!
# Replacing a perturbation by its polynomial insertion
L3483–L3487. The covariance error is controlled by the first absolute
moment of the potential remainder and its product with the test.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- The integral form of the centred insertion agrees with the product-of-means form. -/
theorem centered_insertion_mean {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (s : X → ℝ) (f : X → E)
    (hf : Integrable f μ) (hsf : Integrable (fun z => s z • f z) μ) :
    (∫ z, (s z - ∫ y, s y ∂μ) • f z ∂μ) =
      (∫ z, s z • f z ∂μ) - (∫ z, s z ∂μ) • (∫ z, f z ∂μ) := by
  simp_rw [sub_smul]
  have hc : Integrable (fun z => (∫ y, s y ∂μ) • f z) μ := Integrable.smul _ hf
  rw [integral_sub hsf hc, integral_smul]

/-- The covariance with a scalar insertion is bounded by the moment of the
pointwise product and the product of the absolute moments. -/
theorem centered_insertion_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (s : X → ℝ) (f : X → E)
    (hf : Integrable f μ) (hsf : Integrable (fun z => s z • f z) μ) :
    ‖∫ z, (s z - ∫ y, s y ∂μ) • f z ∂μ‖ ≤
      (∫ z, |s z| * ‖f z‖ ∂μ) + (∫ z, |s z| ∂μ) * (∫ z, ‖f z‖ ∂μ) := by
  rw [centered_insertion_mean μ s f hf hsf]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_smul, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun z => s z • f z)
  · rw [norm_smul]
    exact mul_le_mul
      (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm s)
      (norm_integral_le_integral_norm f) (norm_nonneg _) (integral_nonneg fun z => abs_nonneg _)

/-- Replacing the action insertion by an approximating function incurs only the
corresponding covariance of their difference. -/
theorem insertion_replacement {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (s t : X → ℝ) (f : X → E)
    (hs : Integrable s μ) (ht : Integrable t μ) (hf : Integrable f μ)
    (hsf : Integrable (fun z => s z • f z) μ) (htf : Integrable (fun z => t z • f z) μ) :
    ‖(∫ z, (s z - ∫ y, s y ∂μ) • f z ∂μ) -
      (∫ z, (t z - ∫ y, t y ∂μ) • f z ∂μ)‖ ≤
      (∫ z, |s z - t z| * ‖f z‖ ∂μ) +
        (∫ z, |s z - t z| ∂μ) * (∫ z, ‖f z‖ ∂μ) := by
  let r := fun z => s z - t z
  have hrf : Integrable (fun z => r z • f z) μ := by
    simp_rw [r, sub_smul]
    exact hsf.sub htf
  have H := centered_insertion_bound μ r f hf hrf
  rw [centered_insertion_mean μ r f hf hrf] at H
  rw [centered_insertion_mean μ s f hf hsf,
    centered_insertion_mean μ t f hf htf]
  have hrmean : (∫ z, r z ∂μ) = (∫ z, s z ∂μ) - (∫ z, t z ∂μ) :=
    integral_sub hs ht
  have hrfmean : (∫ z, r z • f z ∂μ) =
      (∫ z, s z • f z ∂μ) - (∫ z, t z • f z ∂μ) := by
    simp_rw [r, sub_smul]
    exact integral_sub hsf htf
  rw [hrmean, hrfmean, sub_smul] at H
  convert H using 1
  abel

end SigmaModel.SpinSource
