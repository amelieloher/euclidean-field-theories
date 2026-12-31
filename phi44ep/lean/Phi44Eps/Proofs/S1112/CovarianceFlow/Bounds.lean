module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Data
import Phi44Eps.Proofs.S1112.CovarianceFlow.Equation
import Phi44Eps.Proofs.S1112.CovarianceFlow.Weak

/-!
# The equation of `𝒟_r` for the integrals of `ψ ∈ C_c(ℝ³)`

Paper `paper/phi44eps.tex`, line 4336 (e.ampl.D). The right side is a finite signed measure whose total variation is at most a continuous function of `r > 0`. So the equation for the Fourier transforms gives the equation for the
integrals of `ψ`, by `hasDerivAt_weak`.
-/

public section

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.CovFlow

variable {ε K r : ℝ}

/-- The right side of e.ampl.D, divided by `r`. -/
private noncomputable def flowMeasure (ε r : ℝ) : SignedMeasure Space :=
  r⁻¹ • (signedConv (signedConv (signedDiff (cutDensityMeasure ε r) 0) (shiftedCov ε r + signedDiff (freeCutCov ε r) 0)) (covDefect ε r) - (1 / 2 : ℝ) • covForcing ε r)

/-- The bound of `(δ₀ + u_r 𝒫_r°)^{*2} * tr_r ℛ_r`. -/
private noncomputable def vertexBound (ε K r : ℝ) : ℝ := (1 + |massShift ε r| * (K / cutMass ε r)) * (1 + |massShift ε r| * (K / cutMass ε r)) * traceBound ε r

private noncomputable def forcingBound (ε K r : ℝ) : ℝ := vertexBound ε K r + vertexBound ε K r * cutMass ε r ^ 2 * (K / cutMass ε r * (K / cutMass ε r))

private noncomputable def flowBound (ε K r : ℝ) : ℝ :=
  |r⁻¹| * (alphaExp ε * cutMass ε r * (K / cutMass ε r + 1 / cutMass ε r) * (K / cutMass ε r + 1 / cutMass ε r) + 1 / 2 * forcingBound ε K r)

private theorem FlowData.tv_vertexTrace_le (H : FlowData ε K) (hr : 0 < r) : tv (vertexTrace ε r) ≤ vertexBound ε K r := by
  have h1 : tv (shiftFactor ε r) ≤ 1 + |massShift ε r| * (K / cutMass ε r) := by
    refine (tv_add_le _ _).trans (add_le_add (tv_dirac_le _) ?_)
    rw [tv_smul]
    exact mul_le_mul_of_nonneg_left (H.tvS r hr) (abs_nonneg _)
  have h0 := (tv_nonneg _).trans h1
  rw [vertexTrace_eq]
  exact (tv_conv_le _ _).trans (mul_le_mul ((tv_conv_le _ _).trans (mul_le_mul h1 h1 (tv_nonneg _) h0)) (H.trace hr).2.1 (tv_nonneg _) (mul_nonneg h0 h0))

private theorem FlowData.tv_forcing_le (H : FlowData ε K) (hr : 0 < r) : tv (covForcing ε r) ≤ forcingBound ε K r := by
  have hd := H.cutMass_pos hr
  have hV := H.tv_vertexTrace_le hr
  have hS := H.tvS r hr
  have hw : |massFactor ε r| ≤ vertexBound ε K r * cutMass ε r ^ 2 := by
    rw [massFactor, H.conv_univ hr, inv_pow, div_inv_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ cutMass ε r ^ 2), ← fourier_zero]
    exact mul_le_mul_of_nonneg_right ((abs_signedFourier_le _ _).trans hV) (by positivity)
  refine (tv_sub_le _ _).trans (add_le_add hV ?_)
  rw [tv_smul]
  exact mul_le_mul hw ((tv_conv_le _ _).trans (mul_le_mul hS hS (tv_nonneg _) ((tv_nonneg _).trans hS))) (tv_nonneg _) ((abs_nonneg _).trans hw)

private theorem FlowData.tv_flow_le (H : FlowData ε K) (hr : 0 < r) : tv (flowMeasure ε r) ≤ flowBound ε K r := by
  obtain ⟨-, g2, -⟩ := H.free hr
  obtain ⟨-, k2, -⟩ := H.kernel hr
  obtain ⟨-, d2, -⟩ := H.defect hr
  have hq := H.density_nonneg hr
  have hs := (tv_add_le (shiftedCov ε r) (signedDiff (freeCutCov ε r) 0)).trans (add_le_add (H.tvS r hr) g2)
  have hs0 := (tv_nonneg _).trans hs
  rw [flowMeasure, tv_smul, flowBound]
  refine mul_le_mul_of_nonneg_left ((tv_sub_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · exact (tv_conv_le _ _).trans (mul_le_mul ((tv_conv_le _ _).trans (mul_le_mul k2 hs (tv_nonneg _) hq)) d2 (tv_nonneg _) (mul_nonneg hq hs0))
  · rw [tv_smul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (H.tv_forcing_le hr) (by norm_num)

private theorem continuousAt_rpow_fun (a : ℝ) (hr : 0 < r) : ContinuousAt (fun s : ℝ => s ^ a) r := Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')

private theorem FlowData.continuousAt_flowBound (H : FlowData ε K) (hr : 0 < r) : ContinuousAt (flowBound ε K) r := by
  have hd : ContinuousAt (cutMass ε) r := (continuousAt_rpow_fun _ hr).div_const _
  have hd0 := (H.cutMass_pos hr).ne'
  have hu : ContinuousAt (massShift ε) r := (hd.div_const _).sub hd
  have hK (a : ℝ) : ContinuousAt (fun s => a / cutMass ε s) r := continuousAt_const.div hd hd0
  have h1 : ContinuousAt (fun s => cutDensity ε s 0) r := by
    have h2 : (fun s => cutDensity ε s 0) = fun s => alphaExp ε * cutMass ε s * (4 * Real.pi * s ^ 2) ^ (-(3 / 2) : ℝ) := by
      funext s
      simp [cutDensity, spaceHeatKernel]
    rw [h2]
    refine (continuousAt_const.mul hd).mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl ?_))
    have := Real.pi_pos
    positivity
  have ht : ContinuousAt (traceBound ε) r :=
    h1.mul (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_rpow_fun _ hr)).mul ((hK _).pow 4)).abs)
  have hA : ContinuousAt (fun s => 1 + |massShift ε s| * (K / cutMass ε s)) r := continuousAt_const.add (hu.abs.mul (hK K))
  have hV : ContinuousAt (vertexBound ε K) r := (hA.mul hA).mul ht
  have hF : ContinuousAt (forcingBound ε K) r := hV.add ((hV.mul (hd.pow 2)).mul ((hK K).mul (hK K)))
  exact (continuousAt_inv₀ hr.ne').abs.mul ((((continuousAt_const.mul hd).mul ((hK K).add (hK 1))).mul ((hK K).add (hK 1))).add (continuousAt_const.mul hF))

private theorem FlowData.sineFree_flow (H : FlowData ε K) (hr : 0 < r) : SineFree (flowMeasure ε r) :=
  ((((H.kernel hr).1.conv ((H.sineFree_shiftedCov hr).add (H.free hr).1)).conv (H.defect hr).1).sub ((H.sineFree_forcing hr).smul _)).smul _

private theorem FlowData.fourier_flow (H : FlowData ε K) (hr : 0 < r) (q : Space) : signedFourier (flowMeasure ε r) q =
    r⁻¹ * (cutDensityFourier ε r q * (signedFourier (shiftedCov ε r) q + freeCutFourier ε r q) * signedFourier (covDefect ε r) q - 1 / 2 * signedFourier (covForcing ε r) q) := by
  rw [flowMeasure, fourier_smul, fourier_sub, fourier_smul, fourier_conv _ (H.defect hr).1, fourier_conv _ ((H.sineFree_shiftedCov hr).add (H.free hr).1), fourier_add,
    (H.kernel hr).2.2, (H.free hr).2.2]

/-- **The equation of `𝒟_r`** (e.ampl.D) for the integrals of `ψ ∈ C_c(ℝ³)`. -/
theorem FlowData.hasDerivAt_defect_weak (H : FlowData ε K) (hr : 0 < r) {ψ : Space → ℝ} (hψ : IsCc ψ) : HasDerivAt (fun r => ∫ᵛ x, ψ x ∂•covDefect ε r)
    (r⁻¹ * ((∫ᵛ x, ψ x ∂•signedConv (signedConv (signedDiff (cutDensityMeasure ε r) 0) (shiftedCov ε r + signedDiff (freeCutCov ε r) 0)) (covDefect ε r)) -
      1 / 2 * ∫ᵛ x, ψ x ∂•covForcing ε r)) r := by
  obtain ⟨M, -, hM⟩ := isCc_bounded hψ
  have hi (μ : SignedMeasure Space) : Integrable ψ μ.variation := vintegrable μ hψ.1.aestronglyMeasurable hM
  have hD : ContinuousAt (fun s => K / cutMass ε s + 1 / cutMass ε s) r := by
    have hd : ContinuousAt (cutMass ε) r := (continuousAt_rpow_fun _ hr).div_const _
    exact (continuousAt_const.div hd (H.cutMass_pos hr).ne').add (continuousAt_const.div hd (H.cutMass_pos hr).ne')
  have hX : ∀ᶠ s in 𝓝 r, tv (covDefect ε s) ≤ max (K / cutMass ε r + 1 / cutMass ε r + 1) (flowBound ε K r + 1) := by
    filter_upwards [hD.eventually_lt continuousAt_const (lt_add_one _), eventually_gt_nhds hr] with s h1 h2
    exact ((H.defect h2).2.1.trans h1.le).trans (le_max_left _ _)
  have hY : ∀ᶠ s in 𝓝 r, tv (flowMeasure ε s) ≤ max (K / cutMass ε r + 1 / cutMass ε r + 1) (flowBound ε K r + 1) := by
    filter_upwards [(H.continuousAt_flowBound hr).eventually_lt continuousAt_const (lt_add_one _), eventually_gt_nhds hr] with s h1 h2
    exact ((H.tv_flow_le h2).trans h1.le).trans (le_max_right _ _)
  refine (hasDerivAt_weak hr (fun s hs => (H.defect hs).1) (fun s hs => H.sineFree_flow hs) hX hY (fun s hs q => ?_) hψ).congr_deriv ?_
  · rw [H.fourier_flow hs]
    exact H.hasDerivAt_defect hs q
  · rw [flowMeasure, vintegral_smul_measure, vintegral_sub_measure _ _ (hi _) (hi _), vintegral_smul_measure]

end Phi44Eps.Proofs.CovFlow
