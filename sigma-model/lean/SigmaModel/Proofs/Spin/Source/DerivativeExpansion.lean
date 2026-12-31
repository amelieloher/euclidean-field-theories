module

public import SigmaModel.Proofs.Spin.Source.TiltCovariance
public import SigmaModel.Proofs.Spin.Source.CovarianceRemainder

/-!
# The differentiated normalized-tilt expansion
L3472–L3489. The derivative contains a tilted mean of the derivative
of the observable and one insertion of the derivative of the potential.
In both terms only the leading observable coefficient needs the
connected polynomial covariance estimate.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- Replacing the observable in a centred insertion costs its first absolute
moment difference multiplied by twice the uniform score bound. -/
theorem centered_observable_change {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : X → ℝ)
    (hs : Integrable s μ) {B : ℝ} (hsB : ∀ z, |s z| ≤ B)
    (f u : X → E) (hf : Integrable f μ) (hu : Integrable u μ)
    (hsf : Integrable (fun z => s z • f z) μ)
    (hsu : Integrable (fun z => s z • u z) μ) :
    ‖(∫ z, (s z - ∫ y, s y ∂μ) • f z ∂μ) -
      (∫ z, (s z - ∫ y, s y ∂μ) • u z ∂μ)‖ ≤
      2 * B * (∫ z, ‖f z - u z‖ ∂μ) := by
  let m := ∫ y, s y ∂μ
  have hm : |m| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm s).trans (by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono hs.norm (integrable_const B) fun z => by
          simpa only [Real.norm_eq_abs] using hsB z)
  have hwi : ∀ z, |s z - m| ≤ 2 * B :=
    fun z => (abs_sub _ _).trans (by linarith [hsB z])
  have hi (v : X → E) (hv : Integrable v μ)
      (hsv : Integrable (fun z => s z • v z) μ) :
      Integrable (fun z => (s z - m) • v z) μ := by
    simp_rw [sub_smul]
    exact hsv.sub (Integrable.smul _ hv)
  have he : (∫ z, (s z - m) • f z ∂μ) - (∫ z, (s z - m) • u z ∂μ) =
      ∫ z, (s z - m) • (f z - u z) ∂μ := by
    rw [← integral_sub (hi f hf hsf) (hi u hu hsu)]
    simp_rw [smul_sub]
  change ‖(∫ z, (s z - m) • f z ∂μ) - (∫ z, (s z - m) • u z ∂μ)‖ ≤ _
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono ((hi f hf hsf).sub (hi u hu hsu) |>.congr
    (ae_of_all _ fun z => (smul_sub _ _ _).symm) |>.norm)
    ((hf.sub hu).norm.const_mul _) fun z => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hwi z) (norm_nonneg _)

/-- A derivative error budget for the translated chart law. -/
theorem tilted_derivative_of_bounds {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (W s : X → ℝ) (hW : Measurable W) {a B : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hB : 0 ≤ B) (hbound : ∀ z, |W z| ≤ a) (hsB : ∀ z, |s z| ≤ B)
    (hs : Integrable s μ) (f df u du : X → E)
    (hf : Integrable f μ) (hdf : Integrable df μ)
    (hu : Integrable u μ) (hdu : Integrable du μ)
    (hsf : Integrable (fun z => s z • f z) μ)
    (hsu : Integrable (fun z => s z • u z) μ)
    (T : E) (B₀ B₁ B₂ : ℝ)
    (hbase : ‖(∫ z, df z ∂μ) - T‖ ≤ B₀)
    (hcov : ‖∫ z, (W z - ∫ y, W y ∂μ) • du z ∂μ‖ ≤ B₁)
    (hscore : ‖∫ z, (s z - ∫ y, s y ∂μ) • u z ∂μ‖ ≤ B₂) :
    let ν := μ.tilted (fun z => -W z)
    let D := (∫ z, df z ∂ν) -
      ((∫ z, s z • f z ∂ν) - (∫ z, s z ∂ν) • (∫ z, f z ∂ν))
    ‖D - T‖ ≤ B₀ + B₁ + B₂ +
      18 * a ^ 2 * (∫ z, ‖df z‖ ∂μ) +
      2 * a * (∫ z, ‖du z - df z‖ ∂μ) +
      460 * a * B * (∫ z, ‖f z‖ ∂μ) +
      2 * B * (∫ z, ‖f z - u z‖ ∂μ) := by
  intro ν D
  let cov := fun ν' : Measure X => (∫ z, s z • f z ∂ν') -
    (∫ z, s z ∂ν') • (∫ z, f z ∂ν')
  let C := ∫ z, (s z - ∫ y, s y ∂μ) • u z ∂μ
  have hm := tilted_mean_of_bounds μ W hW ha' hbound df du hdf hdu T B₀ B₁ hbase hcov
  have hc := tilted_covariance_change μ W hW ha ha' hbound f hf s hs B hB hsB hsf
  have hu' := centered_observable_change μ s hs hsB f u hf hu hsf hsu
  rw [centered_insertion_mean μ s f hf hsf] at hu'
  change ‖cov ν - cov μ‖ ≤ _ at hc
  change ‖cov μ - C‖ ≤ _ at hu'
  change ‖C‖ ≤ _ at hscore
  change ‖(∫ z, df z ∂ν) - T‖ ≤ _ at hm
  change ‖((∫ z, df z ∂ν) - cov ν) - T‖ ≤ _
  rw [show ((∫ z, df z ∂ν) - cov ν) - T =
    ((∫ z, df z ∂ν) - T) - (cov ν - cov μ) - (cov μ - C) - C by abel]
  have h := (norm_sub_le _ C).trans (add_le_add
    ((norm_sub_le _ (cov μ - C)).trans (add_le_add
      ((norm_sub_le _ (cov ν - cov μ)).trans (add_le_add hm hc)) hu')) hscore)
  exact h.trans_eq (by ring)

end SigmaModel.SpinSource
