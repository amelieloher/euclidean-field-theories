module

public import Phi44Eps.Statements.S10.FixedPoint
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Phi44Eps.Proofs.S10.LocalLimit.HeatLaw
import Phi44Eps.Proofs.S1112.Free.Heat

/-!
# Integrals of cosines

Tools for the equations e.ampl.flow1, e.ampl.flow2 (paper `paper/phi44eps.tex`, lines 4286–4303). For a finite measure `μ` with a first moment and a continuous linear form `L`, the function `r ↦ ∫ cos(r L z) dμ(z)` has the
derivative that belongs to the test function `cos(r L z)` in the stationary equations of Lemma 10.3. For an even measure the integral of a sine vanishes, so cosines of sums split into products. The law `K` has the Fourier
transform `e^{-|q|²}`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.CutoffData

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFDerivAt_cos (L : E →L[ℝ] ℝ) (r : ℝ) (z : E) : HasFDerivAt (fun z => Real.cos (r * L z)) (-Real.sin (r * L z) • (r • L)) z :=
  (L.hasFDerivAt.const_mul r).cos

theorem fderiv_cos (L : E →L[ℝ] ℝ) (r : ℝ) (z : E) : fderiv ℝ (fun z => Real.cos (r * L z)) z z = r * (-Real.sin (r * L z) * L z) := by
  rw [(hasFDerivAt_cos L r z).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- `cos(r L z)` is one of the test functions of Lemma 10.3. -/
theorem isPolynomialC1_cos (L : E →L[ℝ] ℝ) (r : ℝ) : IsPolynomialC1 fun z => Real.cos (r * L z) := by
  refine ⟨by fun_prop, 1 + ‖r • L‖, 0, fun z => ?_⟩
  rw [(hasFDerivAt_cos L r z).fderiv, norm_smul, pow_zero, mul_one]
  refine add_le_add (Real.abs_cos_le_one _) (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [norm_neg]
  exact Real.abs_sin_le_one _

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] in
theorem integrable_cos {f : E → ℝ} (hf : Continuous f) : Integrable (fun z => Real.cos (f z)) μ :=
  .of_bound (Real.continuous_cos.comp hf).aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _)

omit [NormedSpace ℝ E] in
theorem integrable_sin {f : E → ℝ} (hf : Continuous f) : Integrable (fun z => Real.sin (f z)) μ :=
  .of_bound (Real.continuous_sin.comp hf).aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_sin_le_one _)

/-- The derivative of the integral of a cosine in the scale. -/
theorem hasDerivAt_integral_cos (hμ : Integrable (fun z => ‖z‖) μ) (L : E →L[ℝ] ℝ) (r : ℝ) :
    HasDerivAt (fun r => ∫ z, Real.cos (r * L z) ∂μ) (∫ z, -Real.sin (r * L z) * L z ∂μ) r := by
  have h1 (s : ℝ) : Continuous fun z => Real.cos (s * L z) := by fun_prop
  have h2 : Continuous fun z => -Real.sin (r * L z) * L z := by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s z => Real.cos (s * L z)) (F' := fun s z => -Real.sin (s * L z) * L z) (bound := fun z => ‖L‖ * ‖z‖) (s := Set.univ) univ_mem
    (.of_forall fun s => (h1 s).aestronglyMeasurable) (integrable_cos (by fun_prop)) h2.aestronglyMeasurable
    (.of_forall fun z s _ => ?_) (hμ.const_mul _) (.of_forall fun z s _ => ?_)).2
  · rw [norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (L.le_opNorm z)
  · simpa using ((hasDerivAt_id s).mul_const (L z)).cos

/-- The derivative of `c r^e ∫ cos(r L z) dμ(z)`, written with the test function `cos(r L z)` and its radial derivative. -/
theorem hasDerivAt_scaled (hμ : Integrable (fun z => ‖z‖) μ) (L : E →L[ℝ] ℝ) (c e : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => c * r ^ e * ∫ z, Real.cos (r * L z) ∂μ)
      (r⁻¹ * (c * r ^ e * (e * (∫ z, Real.cos (r * L z) ∂μ) + ∫ z, fderiv ℝ (fun z => Real.cos (r * L z)) z z ∂μ))) r := by
  refine (((Real.hasDerivAt_rpow_const (p := e) (Or.inl hr.ne')).const_mul c).mul (hasDerivAt_integral_cos hμ L r)).congr_deriv ?_
  simp only [fderiv_cos]
  rw [integral_const_mul, Real.rpow_sub_one hr.ne']
  field_simp

end Derivative

section Even

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- The integral of the sine of a linear form against an even measure is zero. -/
theorem integral_sin_eq_zero (h : μ.map (fun z => -z) = μ) (L : E →L[ℝ] ℝ) : ∫ z, Real.sin (L z) ∂μ = 0 := by
  have h1 : ∫ z, Real.sin (L z) ∂μ = ∫ z, Real.sin (L (-z)) ∂μ := by
    conv_lhs => rw [← h]
    exact integral_map measurable_neg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
  simp only [map_neg, Real.sin_neg, integral_neg] at h1
  linarith

theorem integral_cos_add (h : μ.map (fun z => -z) = μ) (L : E →L[ℝ] ℝ) (a : ℝ) : ∫ z, Real.cos (a + L z) ∂μ = Real.cos a * ∫ z, Real.cos (L z) ∂μ := by
  simp only [Real.cos_add]
  rw [integral_sub ((integrable_cos L.continuous).const_mul _) ((integrable_sin L.continuous).const_mul _), integral_const_mul, integral_const_mul, integral_sin_eq_zero h L]
  ring

end Even

/-! ### The heat law -/

instance instIsProbabilityMeasureHeatLaw : IsProbabilityMeasure heatLaw := LocalLimit.probability_heatLaw

theorem heatLaw_even : heatLaw.map (fun x => -x) = heatLaw := by
  have hc : Continuous (spaceHeatKernel 1) := by unfold spaceHeatKernel; fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun x => f (-x) := hf.comp measurable_neg
  rw [lintegral_map hf measurable_neg, heatLaw, lintegral_withDensity_eq_lintegral_mul _ hc.measurable.ennreal_ofReal hf',
    lintegral_withDensity_eq_lintegral_mul _ hc.measurable.ennreal_ofReal hf, ← lintegral_neg_eq_self]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, neg_neg, spaceHeatKernel, norm_neg]

/-- The Fourier transform of `K`. -/
theorem integral_heatLaw_cos (q : Space) : ∫ v, Real.cos ⟪q, v⟫ ∂heatLaw = Real.exp (-‖q‖ ^ 2) := by
  rw [LocalLimit.integral_heatLaw_eq]
  have h := FreeField.integral_heat_cos one_pos q
  rw [one_mul] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_)) h
  simp only [spaceHeatKernel, FreeField.heat, one_pow]

end Phi44Eps.Proofs.CutoffData
