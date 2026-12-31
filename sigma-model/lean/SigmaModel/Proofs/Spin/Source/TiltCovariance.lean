module

public import SigmaModel.Proofs.Spin.Source.TiltMean

/-!
# Covariances in the differentiated tilted expectation
L3472–L3489, using the translated differentiation at L3338–L3343.
The covariance under a bounded tilt differs from the free covariance
by one additional factor of the size of the potential.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- A small bounded potential changes a mean by its size times the first moment. -/
theorem tilted_mean_change {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (W : X → ℝ) (hW : Measurable W) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hbound : ∀ z, |W z| ≤ a) (f : X → E) (hf : Integrable f μ) :
    ‖(∫ z, f z ∂μ.tilted (fun z => -W z)) - (∫ z, f z ∂μ)‖ ≤
      20 * a * ∫ z, ‖f z‖ ∂μ := by
  have H := tilted_mean_approximant μ W hW ha' hbound f (fun _ => 0) hf (integrable_const 0)
  simp only [smul_zero, integral_zero, add_zero, zero_sub, norm_neg] at H
  refine H.trans ?_
  have hI : 0 ≤ ∫ z, ‖f z‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have h := mul_nonneg ha (sub_nonneg.mpr ha')
  have hn : 18 * a ^ 2 + 2 * a ≤ 20 * a := by nlinarith only [h]
  calc
    _ = (18 * a ^ 2 + 2 * a) * ∫ z, ‖f z‖ ∂μ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hI

/-- Consequence of the first-order mean formula with explicit error budgets. -/
theorem tilted_mean_of_bounds {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : X → ℝ) (hW : Measurable W)
    {a : ℝ} (ha' : a ≤ 1) (hbound : ∀ z, |W z| ≤ a)
    (f u : X → E) (hf : Integrable f μ) (hu : Integrable u μ)
    (T : E) (B₀ B₁ : ℝ)
    (hbase : ‖(∫ z, f z ∂μ) - T‖ ≤ B₀)
    (hcov : ‖∫ z, (W z - ∫ y, W y ∂μ) • u z ∂μ‖ ≤ B₁) :
    ‖(∫ z, f z ∂μ.tilted (fun z => -W z)) - T‖ ≤
      B₀ + B₁ + 18 * a ^ 2 * (∫ z, ‖f z‖ ∂μ) +
        2 * a * (∫ z, ‖u z - f z‖ ∂μ) := by
  have H := tilted_mean_approximant μ W hW ha' hbound f u hf hu
  let A := ∫ z, f z ∂μ.tilted (fun z => -W z)
  let B := ∫ z, f z ∂μ
  let C := ∫ z, (W z - ∫ y, W y ∂μ) • u z ∂μ
  change ‖A - B + C‖ ≤ _ at H
  change ‖C‖ ≤ B₁ at hcov
  change ‖B - T‖ ≤ B₀ at hbase
  change ‖A - T‖ ≤ _
  rw [show A - T = (A - B + C) + (B - T) - C by abel]
  exact (norm_sub_le _ _).trans (by
    have hh := (norm_add_le (A - B + C) (B - T)).trans (add_le_add H hbase)
    linarith only [hh, hcov])

/-- A covariance written as the mean of the product minus the product of means.
Its change under a small tilt is controlled by the uniform score bound. -/
theorem tilted_covariance_change {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : X → ℝ) (hW : Measurable W)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hbound : ∀ z, |W z| ≤ a)
    (f : X → E) (hf : Integrable f μ) (s : X → ℝ) (hs : Integrable s μ)
    (B : ℝ) (hB : 0 ≤ B) (hsB : ∀ z, |s z| ≤ B)
    (hsf : Integrable (fun z => s z • f z) μ) :
    let ν := μ.tilted (fun z => -W z)
    let cov := fun (ν' : Measure X) => (∫ z, s z • f z ∂ν') -
      (∫ z, s z ∂ν') • (∫ z, f z ∂ν')
    ‖cov ν - cov μ‖ ≤ 460 * a * B * ∫ z, ‖f z‖ ∂μ := by
  intro ν cov
  let M := ∫ z, ‖f z‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hsfM : (∫ z, ‖s z • f z‖ ∂μ) ≤ B * M := by
    dsimp only [M]
    rw [← integral_const_mul]
    apply integral_mono hsf.norm (hf.norm.const_mul B)
    intro z
    change ‖s z • f z‖ ≤ B * ‖f z‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hsB z) (norm_nonneg _)
  have hsM : (∫ z, ‖s z‖ ∂μ) ≤ B := by
    simpa using integral_mono hs.norm (integrable_const B) fun z => by
      simpa only [Real.norm_eq_abs] using hsB z
  have hfchange := tilted_mean_change μ W hW ha ha' hbound f hf
  have hschange := tilted_mean_change μ W hW ha ha' hbound s hs
  have hsfchange := tilted_mean_change μ W hW ha ha' hbound (fun z => s z • f z) hsf
  let f₀ := ∫ z, f z ∂μ
  let f₁ := ∫ z, f z ∂ν
  let s₀ := ∫ z, s z ∂μ
  let s₁ := ∫ z, s z ∂ν
  have hf₀ : ‖f₀‖ ≤ M := norm_integral_le_integral_norm _
  have hs₀ : |s₀| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hsM
  have hf₁ : ‖f₁‖ ≤ 21 * M := by
    calc
      _ ≤ ‖f₀‖ + ‖f₁ - f₀‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ _ := by
        change ‖f₁ - f₀‖ ≤ 20 * a * M at hfchange
        nlinarith only [hf₀, hfchange, mul_nonneg hM (sub_nonneg.mpr ha')]
  have hsch : |s₁ - s₀| ≤ 20 * a * B := by
    rw [← Real.norm_eq_abs]
    exact hschange.trans (mul_le_mul_of_nonneg_left hsM (by positivity))
  have hfch : ‖f₁ - f₀‖ ≤ 20 * a * M := hfchange
  have hp : ‖s₁ • f₁ - s₀ • f₀‖ ≤ 440 * a * B * M := by
    rw [show s₁ • f₁ - s₀ • f₀ =
      (s₁ - s₀) • f₁ + s₀ • (f₁ - f₀) by rw [sub_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h₁ := mul_le_mul hsch hf₁ (norm_nonneg _) (by positivity : 0 ≤ 20 * a * B)
    have h₂ := mul_le_mul hs₀ hfch (norm_nonneg _) hB
    nlinarith only [h₁, h₂]
  have hsfch : ‖(∫ z, s z • f z ∂ν) - ∫ z, s z • f z ∂μ‖ ≤ 20 * a * (B * M) :=
    hsfchange.trans (mul_le_mul_of_nonneg_left hsfM (by positivity))
  change ‖((∫ z, s z • f z ∂ν) - s₁ • f₁) -
    ((∫ z, s z • f z ∂μ) - s₀ • f₀)‖ ≤ _
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hsfch hp).trans_eq (by ring))

end SigmaModel.SpinSource
