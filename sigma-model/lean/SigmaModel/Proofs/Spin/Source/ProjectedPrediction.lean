module

public import SigmaModel.Proofs.Spin.Source.MeanAssembly
public import SigmaModel.Proofs.Spin.Contraction.PointLaw
public import SigmaModel.Proofs.Spin.Source.OutputReadout

/-!
# Scalar projection of the realized prediction and its translation derivative
L3472–L3485. Subtracting the constant pole harmonic leaves the
centered covariance term and the derivative formula unchanged.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction

/-- Subtracting a constant after projection has no effect on the centered score covariance. -/
theorem projected_score_covariance {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → E) (L : E →L[ℝ] ℝ)
    (s : Ω → ℝ) (H g : ℝ) (hF : Integrable F μ) (hs : Integrable s μ)
    (hsm : Measurable s) (hbound : ∀ z, |s z| ≤ g)
    (hcov : Integrable (fun z => (s z - ∫ y, s y ∂μ) • F z) μ) :
    let f := fun z => L (F z) - H
    L (∫ z, (s z - ∫ y, s y ∂μ) • F z ∂μ) =
      (∫ z, s z * f z ∂μ) - (∫ z, s z ∂μ) * (∫ z, f z ∂μ) := by
  intro f
  have hLF : Integrable (fun z => L (F z)) μ := L.integrable_comp hF
  have hf : Integrable f μ := hLF.sub (integrable_const H)
  have hsF : Integrable (fun z => s z * L (F z)) μ :=
    integrable_scalar_score μ s _ hsm hLF g hbound
  have hi : Integrable (fun z => s z * f z) μ :=
    integrable_scalar_score μ s f hsm hf g hbound
  rw [← L.integral_comp_comm hcov]
  simp_rw [map_smul, smul_eq_mul, sub_mul]
  rw [integral_sub hsF (hLF.const_mul _), integral_const_mul]
  have h1 : (∫ z, f z ∂μ) = (∫ z, L (F z) ∂μ) - H := by
    unfold f
    rw [integral_sub hLF (integrable_const H), integral_const]
    simp
  have h2 : (∫ z, s z * f z ∂μ) = (∫ z, s z * L (F z) ∂μ) - H * ∫ z, s z ∂μ := by
    have he : (fun z => s z * f z) = fun z => s z * L (F z) - H * s z := by
      funext z
      dsimp only [f]
      ring
    rw [he, integral_sub hsF (hs.const_mul H), integral_const_mul]
  rw [h1, h2]
  ring

/-- The scalar derivative of a smooth readout agrees with the derivative of its
projection. -/
theorem projected_readout_derivative {I E : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : I → E) (hF : Differentiable ℝ F) (L : E →L[ℝ] ℝ) (z h : I) :
    fderiv ℝ (L ∘ F) z h = L (fderiv ℝ F z h) := by
  rw [fderiv_comp z L.differentiableAt (hF z), L.fderiv, ContinuousLinearMap.comp_apply]

/-- A point-source estimate can be read out in the prescribed spin velocity. -/
theorem full_output_test_direction {X : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (e : Sph n) (V : Config X n) (u : X → Amb n)
    (ht : ∀ y, inner ℝ (V y : Amb n) (u y) = 0)
    (p : X → ℝ) (L : Tensor n l →L[ℝ] ℝ)
    {g σ : ℝ} (hσ : 0 < σ) (hg₀ : g ≠ 0) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2)
    (hV : ∀ y, 0 < inner ℝ (e : Amb n) (V y : Amb n))
    (hw : ∀ y, ‖g⁻¹ • spinProj e (V y : Amb n)‖ < σ ^ 20) :
    let w : X × Fin n → ℝ := fun j => (g⁻¹ • spinProj e (V j.1 : Amb n) : Amb n) j.2
    let h : X × Fin n → ℝ := fun j => (g⁻¹ • spinProj e (u j.1) : Amb n) j.2
    let F := fun z => L (spinLinear (n := n) l p (fun x => spinChartReadAmbient e g σ z x))
    F w = L (spinLinear l p (ambientConfig V)) ∧
    fderiv ℝ F w h = L (fderiv ℝ (spinLinear l p) (ambientConfig V) u) := by
  intro w h F
  have he := full_chart_readout e V hσ hg₀ (hg.trans_lt (by norm_num))
    (fun y => (hV y).le) (fun y => (hw y).le)
  have he' : spinChartReadAmbient e g σ w = V := he
  have hcurve := full_chart_tangent_curve e V u ht hσ hg₀ hg hV hw
  have hF : ContDiff ℝ 1 F := by
    let R := fun z : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient e g σ z)
    have hr : R = fun z => ambientChartReadout g σ ((e : Amb n), z) :=
      funext fun z => (ambientChartReadout_agrees e hσ (hg.trans_lt (by norm_num)) z).symm
    have hR : ContDiff ℝ 1 R := by
      rw [hr]
      exact (ambientChartReadout_smooth hσ (hg.trans_lt (by norm_num))).comp
        (contDiff_const.prodMk contDiff_id)
    exact L.contDiff.comp ((spinLinear_smooth hn p).comp hR)
  have hf := (spinLinear_smooth (n := n) (l := l) hn p).differentiable one_ne_zero
  have hG := L.hasFDerivAt.comp (ambientConfig V) (hf _).hasFDerivAt
  have hcurve' : HasDerivAt
      (fun t : ℝ => ambientConfig (spinChartReadAmbient e g σ (w + t • h))) u 0 :=
    hcurve
  have hzero : w + (0 : ℝ) • h = w := by simp
  have h0 : ambientConfig (spinChartReadAmbient e g σ (w + (0 : ℝ) • h)) = ambientConfig V := by
    rw [hzero, he']
  rw [← h0] at hG
  have H := hG.comp_hasDerivAt 0 hcurve'
  rw [h0] at H
  have hline : HasDerivAt (fun t : ℝ => w + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add w
  have HF := (hF.differentiable one_ne_zero w).hasFDerivAt
  rw [← hzero] at HF
  have HF' := HF.comp_hasDerivAt 0 hline
  rw [hzero] at HF'
  refine ⟨?_, ?_⟩
  · change L (spinLinear l p (ambientConfig (spinChartReadAmbient e g σ w))) = _
    rw [he']
  · exact HF'.unique H

end SigmaModel.SpinSource
