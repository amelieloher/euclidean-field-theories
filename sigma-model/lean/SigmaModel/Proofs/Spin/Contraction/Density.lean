module

public import SigmaModel.Defs.Spin.Chart
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-!
# Translating the chart density for SpinCentredContraction

The fixed Gaussian reference measure of L3338–L3341.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg

/-- Express a chart prediction using a centred Gaussian and a translated test. -/
theorem translated_chart_predict {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ) (f : (I → ℝ) → E)
    (hW : Measurable W) (hf : StronglyMeasurable f) :
    let μ := gaussianCoords 0 P
    let Z := ∫ z, Real.exp (-W (m + z)) ∂μ
    spinChartPredict P m W f =
      Z⁻¹ • ∫ z, Real.exp (-W (m + z)) • f (m + z) ∂μ := by
  dsimp only
  let μ := gaussianCoords 0 P
  let T : (I → ℝ) → (I → ℝ) := fun z => m + z
  have hT : Measurable T := measurable_const.add measurable_id
  have hmap : μ.map T = gaussianCoords m P := Homotopy.gaussian_coords_translate m P
  let ρ : (I → ℝ) → ℝ := fun z => Real.exp (-W z)
  have hρ : Measurable ρ := hW.neg.exp
  have hZ : (∫ z, ρ z ∂μ.map T) = ∫ z, ρ (T z) ∂μ :=
    integral_map hT.aemeasurable hρ.aestronglyMeasurable
  unfold spinChartPredict spinChartLaw
  rw [integral_tilted, ← hmap]
  change (∫ z, (ρ z / ∫ v, ρ v ∂μ.map T) • f z ∂μ.map T) = _
  rw [hZ]
  let Z := ∫ z, ρ (T z) ∂μ
  have hg : AEStronglyMeasurable (fun z => (ρ z / Z) • f z) (μ.map T) :=
    (hρ.div_const Z).aestronglyMeasurable.smul hf.aestronglyMeasurable
  rw [show (∫ z, (ρ z / Z) • f z ∂μ.map T) =
    ∫ z, (ρ (T z) / Z) • f (T z) ∂μ from integral_map hT.aemeasurable hg]
  simp only [T, ρ, div_eq_mul_inv, mul_comm _ Z⁻¹, mul_smul, integral_smul]
  rfl

/-- The covariance term of L3456 is bounded by the score bound and the first test moment. -/
theorem covariance_term_bound {X : Type*} [MeasurableSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : X → ℝ) (f : X → E)
    (hW : Integrable W μ) (hf : Integrable f μ) {M : ℝ}
    (hBound : ∀ᵐ z ∂μ, |W z| ≤ M) :
    ‖∫ z, (W z - ∫ y, W y ∂μ) • f z ∂μ‖ ≤
      (2 * M) * ∫ z, ‖f z‖ ∂μ := by
  let a := ∫ z, W z ∂μ
  have ha : |a| ≤ M := by
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono_ae (by simpa only [Real.norm_eq_abs] using hW.norm)
      (integrable_const M) hBound
    simpa using h
  let g : X → E := fun z => (W z - a) • f z
  have hnorm : ∀ᵐ z ∂μ, ‖g z‖ ≤ (2 * M) * ‖f z‖ := by
    filter_upwards [hBound] with z hz
    have h := (abs_sub (W z) a).trans (add_le_add hz ha)
    rw [show M + M = 2 * M by ring] at h
    rw [show ‖g z‖ = |W z - a| * ‖f z‖ from norm_smul _ _]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hi := hf.norm.const_mul (2 * M)
  have hg : Integrable g μ :=
    hi.mono' ((hW.aestronglyMeasurable.sub aestronglyMeasurable_const).smul
      hf.aestronglyMeasurable) hnorm
  calc
    ‖∫ z, g z ∂μ‖ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm g
    _ ≤ ∫ z, (2 * M) * ‖f z‖ ∂μ := integral_mono_ae hg.norm hi hnorm
    _ = _ := integral_const_mul _ _

/-- Subtracting the potential at a reference input preserves the normalized prediction. -/
theorem chart_predict_sub_const {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ) (f : (I → ℝ) → E) (a : ℝ) :
    spinChartPredict P m (fun z => W z - a) f = spinChartPredict P m W f := by
  unfold spinChartPredict spinChartLaw
  rw [integral_tilted, integral_tilted]
  have he (z : I → ℝ) : Real.exp (-(W z - a)) = Real.exp a * Real.exp (-W z) := by
    rw [show -(W z - a) = a + -W z by ring, Real.exp_add]
  simp only [he, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos a).ne']

end SigmaModel.SpinContraction
