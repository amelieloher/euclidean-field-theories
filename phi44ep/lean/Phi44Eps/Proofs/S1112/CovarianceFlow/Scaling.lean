module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Data
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.CovarianceFlow.Weak
import Phi44Eps.Proofs.S1112.CutoffData.Transforms

/-!
# The shifted covariance at large `r`

Paper `paper/phi44eps.tex`, lines 4365–4369. `𝒫_r°` and `𝒫_r` are obtained from their values at `r = 1` by scaling, and `𝒫_1° - 𝒫_1 = u_1 𝒫_1° * 𝒫_1`. Both facts are read off from the Fourier transforms. In place of Young's
inequality the proof uses the bounds e.ampl.conv: `|ψ(rx)| ≤ C_ψ r⁻² |x|⁻²`, so `|∫ψ d(𝒫_r° - 𝒫_r)| ≤ C_ψ r^{α-2}`, with a constant that may depend on `ε`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.CovFlow

variable {ε K r : ℝ}

theorem isCc_dilate {ψ : Space → ℝ} (hψ : IsCc ψ) (hr : 0 < r) : IsCc fun x => ψ (r • x) := ⟨hψ.1.comp (by fun_prop), hψ.2.comp_smul hr.ne'⟩

private theorem cutMass_scale (ε : ℝ) (r : ℝ) : cutMass ε r = r ^ (-alphaExp ε) * cutMass ε 1 := by
  rw [cutMass, cutMass, Real.one_rpow]
  ring

theorem FlowData.chi_nonneg (H : FlowData ε K) : 0 ≤ fixedScaledChi ε := div_nonneg (zero_le_one.trans H.one_le) (H.cutMass_pos one_pos).le

private theorem FlowData.fourierP_scale (H : FlowData ε K) (hr : 0 < r) (q : Space) : measureFourier (fixedCutCov ε r) q = r ^ alphaExp ε * measureFourier (fixedCutCov ε 1) (r • q) := by
  rw [CutoffData.measureFourier_fixedCutCov H.chi_nonneg hr, CutoffData.measureFourier_fixedCutCov H.chi_nonneg one_pos]
  simp only [Real.one_rpow, mul_one, one_mul, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
  ring

/-- The scaling of `𝒫_r°`. -/
private theorem FlowData.shifted_scale (H : FlowData ε K) (hr : 0 < r) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    ∫ᵛ x, ψ x ∂•shiftedCov ε r = r ^ alphaExp ε * ∫ᵛ x, ψ (r • x) ∂•shiftedCov ε 1 := by
  have hS := H.sineFree_shiftedCov one_pos
  have hm : Measurable fun x : Space => r • x := by fun_prop
  have hmap (f : Space → ℝ) (hf : Continuous f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) : ∫ᵛ x, f x ∂•(r ^ alphaExp ε • (shiftedCov ε 1).map fun x => r • x) = r ^ alphaExp ε * ∫ᵛ x, f (r • x) ∂•shiftedCov ε 1 := by
    rw [vintegral_smul_measure, VectorMeasure.integral_map hm hf.aestronglyMeasurable (vintegrable _ (hf.comp (by fun_prop : Continuous fun x : Space => r • x)).aestronglyMeasurable fun x => hM _)]
  obtain ⟨M, -, hM⟩ := isCc_bounded hψ
  rw [← hmap ψ hψ.1 M hM]
  refine vintegral_eq_of_fourier (H.sineFree_shiftedCov hr) (fun q => ?_) (fun q => ?_) hψ
  · rw [hmap _ (by fun_prop) 1 fun _ => Real.abs_sin_le_one _]
    have h := hS (r • q)
    simp only [real_inner_smul_left] at h
    simp only [real_inner_smul_right, h, mul_zero]
  · have h1 : signedFourier (r ^ alphaExp ε • (shiftedCov ε 1).map fun x => r • x) q = r ^ alphaExp ε * signedFourier (shiftedCov ε 1) (r • q) := by
      rw [signedFourier, hmap _ (by fun_prop) 1 fun _ => Real.abs_cos_le_one _, signedFourier]
      simp only [real_inner_smul_left, real_inner_smul_right]
    have h2 : massShift ε r = r ^ (-alphaExp ε) * massShift ε 1 := by
      rw [massShift, massShift, cutMass_scale ε r]
      ring
    have h3 : r ^ (-alphaExp ε) * r ^ alphaExp ε = 1 := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    have h4 : massShift ε r * (r ^ alphaExp ε * measureFourier (fixedCutCov ε 1) (r • q)) = massShift ε 1 * measureFourier (fixedCutCov ε 1) (r • q) := by
      rw [h2]
      linear_combination massShift ε 1 * measureFourier (fixedCutCov ε 1) (r • q) * h3
    rw [h1, (H.fourierS r hr q).2, (H.fourierS 1 one_pos _).2, H.fourierP_scale hr, h4, mul_div_assoc]

/-- `𝒫_1° - 𝒫_1 = u_1 𝒫_1° * 𝒫_1`, integrated over the first factor last. -/
private theorem FlowData.shifted_sub (H : FlowData ε K) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    ∫ᵛ x, ψ x ∂•shiftedCov ε 1 - ∫ x, ψ x ∂fixedCutCov ε 1 = massShift ε 1 * ∫ᵛ y, (∫ x, ψ (y + x) ∂fixedCutCov ε 1) ∂•shiftedCov ε 1 := by
  have := H.finP 1 one_pos
  have hS := H.sineFree_shiftedCov one_pos
  obtain ⟨M, -, hM⟩ := isCc_bounded hψ
  have hP : SineFree (signedDiff (fixedCutCov ε 1) 0) := sineFree_signedDiff (integral_sin_of_even (H.evenP 1 one_pos)) fun q => by simp
  have hint (f : Space → ℝ) (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M) : ∫ᵛ x, f x ∂•signedDiff (fixedCutCov ε 1) 0 = ∫ x, f x ∂fixedCutCov ε 1 := by
    have h := KernelNorm.integral_signedDiff (fixedCutCov ε 1) 0 (f := f) (.of_bound hf.aestronglyMeasurable M (.of_forall hfM)) (by simp)
    simpa using h
  have hF (q : Space) : signedFourier (signedDiff (fixedCutCov ε 1) 0) q = measureFourier (fixedCutCov ε 1) q := by
    rw [fourier_signedDiff]
    simp [measureFourier]
  have hi (μ : SignedMeasure Space) : Integrable ψ μ.variation := vintegrable μ hψ.1.aestronglyMeasurable hM
  have h1 := vintegral_eq_of_fourier (hS.sub hP) ((hS.conv hP).smul (massShift ε 1)) (fun q => ?_) hψ
  · rw [vintegral_sub_measure _ _ (hi _) (hi _), hint ψ hψ.1 hM, vintegral_smul_measure, vintegral_conv _ _ hψ.1 hM] at h1
    rw [h1]
    congr 2
    funext y
    exact hint _ (hψ.1.comp (by fun_prop)) fun x => hM _
  · obtain ⟨p1, p2⟩ := H.fourierS 1 one_pos q
    rw [fourier_sub, fourier_smul, fourier_conv _ hP, hF, p2]
    rw [div_mul_eq_mul_div, mul_div_assoc', eq_div_iff p1.ne', sub_mul, div_mul_cancel₀ _ p1.ne']
    ring

/-- The difference of the integrals against `𝒫_r°` and `𝒫_r`, at the scale one. -/
theorem FlowData.shifted_sub_scale (H : FlowData ε K) (hr : 0 < r) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    ∫ᵛ x, ψ x ∂•shiftedCov ε r - fixedScaledChi ε * r ^ alphaExp ε * ∫ z, ψ (r • z) ∂fixedProfile ε =
      r ^ alphaExp ε * (massShift ε 1 * ∫ᵛ y, (∫ x, ψ (r • (y + x)) ∂fixedCutCov ε 1) ∂•shiftedCov ε 1) := by
  have h1 := H.shifted_sub (isCc_dilate hψ hr)
  have h2 : ∫ x, ψ (r • x) ∂fixedCutCov ε 1 = fixedScaledChi ε * ∫ z, ψ (r • z) ∂fixedProfile ε := by
    rw [fixedCutCov, Real.one_rpow, mul_one, integral_smul_measure, ENNReal.toReal_ofReal H.chi_nonneg, smul_eq_mul]
    simp
  rw [H.shifted_scale hr hψ, ← h1, h2]
  ring

end Phi44Eps.Proofs.CovFlow
