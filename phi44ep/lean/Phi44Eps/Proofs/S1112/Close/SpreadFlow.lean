module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.Close.SpreadEven
import Phi44Eps.Proofs.S1112.Close.Translate
import Phi44Eps.Proofs.S1112.CovarianceFlow.Signed
import Phi44Eps.Proofs.S1112.CovarianceFlow.Weak

/-!
# The derivative of `𝒩_{s,r}` in `r`

Paper `paper/phi44eps.tex`, line 4429: "`𝒩_{s,r} = δ₀ + ∫_s^r 𝒩_{s,t} * 𝒫_t * Q_t dt/t`". It is used here in the form `r ∂_r ∫ψ d𝒩_{s,r} = ∫ψ d(𝒩_{s,r} * 𝒫_r * Q_r)` for `ψ ∈ C_c(ℝ³)`. This follows from the Fourier transform of
`𝒩_{s,r}`. For the difference of `ψ` and a translate of `ψ` the derivative is at most `αy_* |a| r⁻² (r/s)^{αy_*}` (line 4430).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.ClosePoints

open CovFlow

/-- What the proof of Lemma 12.3 uses of the fixed point. -/
structure SpreadData (ε : ℝ) : Prop where
  mass_pos : ∀ r : ℝ, 0 < r → 0 < cutMass ε r
  alpha_nonneg : 0 ≤ alphaExp ε
  y_nonneg : 0 ≤ fixedMass ε
  lower : 3 / 2 ≤ alphaExp ε * fixedMass ε
  upper : alphaExp ε * fixedMass ε ≤ 3
  cov : ∀ r : ℝ, 0 < r → fixedCutCov ε r univ = ENNReal.ofReal (fixedMass ε / cutMass ε r)
  even : ∀ r : ℝ, 0 < r → IsEvenMeasure (fixedCutCov ε r)
  law : ∀ s r : ℝ, 0 < s → s < r → spreadLaw ε s r univ = ENNReal.ofReal ((r / s) ^ (alphaExp ε * fixedMass ε)) ∧
    ∀ q : Space, IntervalIntegrable (fun t => cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t) volume s r ∧
      measureFourier (spreadLaw ε s r) q = Real.exp (∫ t in s..r, cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t)
  cont : ∀ (q : Space) (t : ℝ), 0 < t → ContinuousAt (fun t => measureFourier (fixedCutCov ε t) q) t

variable {ε s r : ℝ} (H : SpreadData ε)

include H

theorem SpreadData.finite_spread (hs : 0 < s) (hsr : s < r) : IsFiniteMeasure (spreadLaw ε s r) := ⟨by rw [(H.law s r hs hsr).1]; exact ENNReal.ofReal_lt_top⟩

theorem SpreadData.spread_univ (hs : 0 < s) (hsr : s < r) : (spreadLaw ε s r).real univ = (r / s) ^ (alphaExp ε * fixedMass ε) := by
  rw [measureReal_def, (H.law s r hs hsr).1, ENNReal.toReal_ofReal (Real.rpow_nonneg (div_pos (hs.trans hsr) hs).le _)]

private theorem SpreadData.finite_cov (hr : 0 < r) : IsFiniteMeasure (fixedCutCov ε r) := ⟨by rw [H.cov r hr]; exact ENNReal.ofReal_lt_top⟩

private theorem SpreadData.cov_univ (hr : 0 < r) : (fixedCutCov ε r).real univ = fixedMass ε / cutMass ε r := by
  rw [measureReal_def, H.cov r hr, ENNReal.toReal_ofReal (div_nonneg H.y_nonneg (H.mass_pos r hr).le)]

private theorem SpreadData.jump_nonneg (hr : 0 < r) : 0 ≤ alphaExp ε * cutMass ε r := mul_nonneg H.alpha_nonneg (H.mass_pos r hr).le

omit H in
/-- `(𝒩_{s,r} * 𝒫_r * Q_r)/r`. -/
private noncomputable def slope (ε s r : ℝ) : SignedMeasure Space :=
  r⁻¹ • signedConv (signedConv (signedDiff (spreadLaw ε s r) 0) (signedDiff (fixedCutCov ε r) 0)) (signedDiff (cutDensityMeasure ε r) 0)

omit H in
private theorem tv_positive (μ : Measure Space) [IsFiniteMeasure μ] : tv (signedDiff μ 0) ≤ μ.real univ := by simpa using tv_signedDiff_le μ 0

omit H in
private theorem sineFree_positive {μ : Measure Space} [IsFiniteMeasure μ] (h : IsEvenMeasure μ) : SineFree (signedDiff μ 0) :=
  sineFree_signedDiff (integral_sin_of_even h) (by simp)

omit H in
private theorem fourier_positive (μ : Measure Space) [IsFiniteMeasure μ] (q : Space) : signedFourier (signedDiff μ 0) q = measureFourier μ q := by
  rw [fourier_signedDiff]
  simp [measureFourier]

omit H in
private theorem integral_positive (μ : Measure Space) [IsFiniteMeasure μ] {f : Space → ℝ} (hf : Integrable f μ) : ∫ᵛ x, f x ∂•signedDiff μ 0 = ∫ x, f x ∂μ := by
  rw [KernelNorm.integral_signedDiff μ 0 hf integrable_zero_measure, integral_zero_measure, sub_zero]

/-- The total variation of `𝒩_{s,r} * 𝒫_r`. -/
private theorem SpreadData.tv_inner (hs : 0 < s) (hsr : s < r) :
    tv (signedConv (signedDiff (spreadLaw ε s r) 0) (signedDiff (fixedCutCov ε r) 0)) ≤ (r / s) ^ (alphaExp ε * fixedMass ε) * (fixedMass ε / cutMass ε r) := by
  have := H.finite_spread hs hsr
  have := H.finite_cov (hs.trans hsr)
  refine (tv_conv_le _ _).trans ?_
  rw [← H.spread_univ hs hsr, ← H.cov_univ (hs.trans hsr)]
  exact mul_le_mul (tv_positive _) (tv_positive _) (tv_nonneg _) measureReal_nonneg

private theorem SpreadData.tv_slope (hs : 0 < s) (hsr : s < r) : tv (slope ε s r) ≤ r⁻¹ * ((r / s) ^ (alphaExp ε * fixedMass ε) * (alphaExp ε * fixedMass ε)) := by
  have hr := hs.trans hsr
  have hd := H.mass_pos r hr
  have := finite_cutDensityMeasure (ε := ε) hr
  have h0 : 0 ≤ (r / s) ^ (alphaExp ε * fixedMass ε) := Real.rpow_nonneg (div_pos hr hs).le _
  rw [slope, tv_smul, abs_of_pos (inv_pos.2 hr)]
  refine mul_le_mul_of_nonneg_left ((tv_conv_le _ _).trans ?_) (inv_pos.2 hr).le
  refine (mul_le_mul (H.tv_inner hs hsr) ((tv_positive _).trans_eq (cutDensityMeasure_univ hr (H.jump_nonneg hr))) (tv_nonneg _) (mul_nonneg h0 (div_nonneg H.y_nonneg hd.le))).trans_eq ?_
  field_simp

private theorem SpreadData.sineFree_slope (hs : 0 < s) (hsr : s < r) : SineFree (slope ε s r) := by
  have hr := hs.trans hsr
  have := H.finite_spread hs hsr
  have := H.finite_cov hr
  have := finite_cutDensityMeasure (ε := ε) hr
  exact (((sineFree_positive (spreadLaw_even hs hsr.le H.even)).conv (sineFree_positive (H.even r hr))).conv (sineFree_positive (isEven_cutDensityMeasure ε r))).smul _

private theorem SpreadData.fourier_slope (hs : 0 < s) (hsr : s < r) (q : Space) :
    signedFourier (slope ε s r) q = measureFourier (spreadLaw ε s r) q * (cutDensityFourier ε r q * measureFourier (fixedCutCov ε r) q / r) := by
  have hr := hs.trans hsr
  have := H.finite_spread hs hsr
  have := H.finite_cov hr
  have := finite_cutDensityMeasure (ε := ε) hr
  rw [slope, fourier_smul, fourier_conv _ (sineFree_positive (isEven_cutDensityMeasure ε r)), fourier_conv _ (sineFree_positive (H.even r hr)), fourier_positive, fourier_positive, fourier_positive,
    measureFourier_cutDensityMeasure hr (H.jump_nonneg hr)]
  ring

/-- The equation of the Fourier transforms. -/
private theorem SpreadData.hasDerivAt_fourier (hs : 0 < s) (hsr : s < r) (q : Space) :
    HasDerivAt (fun r => Real.exp (∫ t in s..r, cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t)) (signedFourier (slope ε s r) q) r := by
  have hr := hs.trans hsr
  have hc (t : ℝ) (ht : 0 < t) : ContinuousAt (fun t => cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t) t := by
    have k : ContinuousAt (fun t => cutDensityFourier ε t q) t := by
      unfold cutDensityFourier cutMass
      exact (continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (.inl ht.ne')).div_const _)).mul (by fun_prop)
    exact (k.mul (H.cont q t ht)).div continuousAt_id ht.ne'
  have hm : StronglyMeasurableAtFilter (fun t => cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t) (𝓝 r) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (fun t ht => (hc t ht).continuousWithinAt) r hr
  have h := (intervalIntegral.integral_hasDerivAt_right ((H.law s r hs hsr).2 q).1 hm (hc r hr)).exp
  rwa [H.fourier_slope hs hsr, ((H.law s r hs hsr).2 q).2]

/-- `r ∂_r ∫ψ d𝒩_{s,r} = ∫ψ d(𝒩_{s,r} * 𝒫_r * Q_r)` for `ψ ∈ C_c(ℝ³)`. -/
private theorem SpreadData.hasDerivAt_pairing (hs : 0 < s) (hsr : s < r) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    HasDerivAt (fun r => ∫ x, ψ x ∂spreadLaw ε s r) (∫ᵛ x, ψ x ∂•slope ε s r) r := by
  have hv {v : ℝ} (h : 0 < v) : s < s + v := lt_add_of_pos_right s h
  have hv0 : 0 < r - s := sub_pos.2 hsr
  obtain ⟨M, -, hM⟩ := isCc_bounded hψ
  have hpos {v : ℝ} (h : 0 < v) : (0 : ℝ) < s + v := hs.trans (hv h)
  have c1 : ContinuousAt (fun v => ((s + v) / s) ^ (alphaExp ε * fixedMass ε)) (r - s) :=
    ContinuousAt.rpow_const (by fun_prop) (.inl (div_pos (hpos hv0) hs).ne')
  have c2 : ContinuousAt (fun v => (s + v)⁻¹ * (((s + v) / s) ^ (alphaExp ε * fixedMass ε) * (alphaExp ε * fixedMass ε))) (r - s) :=
    (ContinuousAt.inv₀ (by fun_prop) (hpos hv0).ne').mul (c1.mul continuousAt_const)
  have hX (v : ℝ) (h : 0 < v) : tv (signedDiff (spreadLaw ε s (s + v)) 0) ≤ ((s + v) / s) ^ (alphaExp ε * fixedMass ε) := by
    have := H.finite_spread hs (hv h)
    exact (tv_positive _).trans_eq (H.spread_univ hs (hv h))
  set M₁ := ((s + (r - s)) / s) ^ (alphaExp ε * fixedMass ε) + 1 with hM₁
  set M₂ := (s + (r - s))⁻¹ * (((s + (r - s)) / s) ^ (alphaExp ε * fixedMass ε) * (alphaExp ε * fixedMass ε)) + 1 with hM₂
  have h := hasDerivAt_weak (X := fun v => signedDiff (spreadLaw ε s (s + v)) 0) (Y := fun v => slope ε s (s + v)) (M := max M₁ M₂) hv0
    (fun v h => by
      have := H.finite_spread hs (hv h)
      exact sineFree_positive (spreadLaw_even hs (hv h).le H.even))
    (fun v h => H.sineFree_slope hs (hv h))
    (by
      filter_upwards [lt_mem_nhds hv0, c1.eventually (gt_mem_nhds (lt_add_one _))] with v h1 h2
      exact ((hX v h1).trans h2.le).trans (le_max_left _ _))
    (by
      filter_upwards [lt_mem_nhds hv0, c2.eventually (gt_mem_nhds (lt_add_one _))] with v h1 h2
      exact ((H.tv_slope hs (hv h1)).trans h2.le).trans (le_max_right _ _))
    (fun v h q => by
      have h1 := (H.hasDerivAt_fourier hs (hv h) q).comp_const_add s v
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with w hw
      have := H.finite_spread hs (hv hw)
      rw [fourier_positive, ((H.law s _ hs (hv hw)).2 q).2]) hψ
  have h' := HasDerivAt.comp_sub_const (x := r) (a := s) (hf := h)
  simp only [add_sub_cancel] at h'
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hsr] with t ht
  have := H.finite_spread hs ht
  rw [integral_positive _ (.of_bound hψ.1.aestronglyMeasurable M (.of_forall hM))]

/-- The derivative of the integral of `ψ(· + a) - ψ`. -/
theorem SpreadData.exists_deriv (hs : 0 < s) (hsr : s < r) (a : Space) {ψ : Space → ℝ} (hψ : IsCc ψ) (h1 : ∀ x, |ψ x| ≤ 1) :
    ∃ D : ℝ, HasDerivAt (fun r => ∫ x, (ψ (x + a) - ψ x) ∂spreadLaw ε s r) D r ∧ |D| ≤ alphaExp ε * fixedMass ε * ‖a‖ * ((r / s) ^ (alphaExp ε * fixedMass ε) / r ^ 2) := by
  have hr := hs.trans hsr
  have hd := H.mass_pos r hr
  have := finite_cutDensityMeasure (ε := ε) hr
  have hF : IsCc fun x => ψ (x + a) - ψ x :=
    ⟨(hψ.1.comp (continuous_id.add continuous_const)).sub hψ.1, HasCompactSupport.sub (hψ.2.comp_homeomorph (Homeomorph.addRight a)) hψ.2⟩
  have hF2 (x : Space) : |ψ (x + a) - ψ x| ≤ 2 := (abs_sub _ _).trans (by linarith [h1 (x + a), h1 x])
  refine ⟨_, H.hasDerivAt_pairing hs hsr hF, ?_⟩
  have hb (x : Space) : |∫ᵛ y, (ψ (x + y + a) - ψ (x + y)) ∂•signedDiff (cutDensityMeasure ε r) 0| ≤ alphaExp ε * cutMass ε r * (‖a‖ / r) := by
    have hc : Continuous fun y => ψ (x + y + a) - ψ (x + y) := hF.1.comp (continuous_const.add continuous_id)
    rw [integral_positive _ (.of_bound hc.aestronglyMeasurable 2 (.of_forall fun y => hF2 _))]
    have h := cutDensityMeasure_translate_le hr (H.jump_nonneg hr) a (f := fun y => ψ (x + y)) (hψ.1.comp (continuous_const.add continuous_id)).measurable (fun y => h1 _)
    simpa only [add_assoc] using h
  rw [slope, vintegral_smul_measure, vintegral_conv _ _ hF.1 hF2, abs_mul, abs_of_pos (inv_pos.2 hr)]
  have h0 : 0 ≤ alphaExp ε * cutMass ε r * (‖a‖ / r) := mul_nonneg (H.jump_nonneg hr) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((abs_vintegral_le _ h0 hb).trans (mul_le_mul_of_nonneg_left (H.tv_inner hs hsr) h0)) (inv_pos.2 hr).le).trans_eq ?_
  field_simp

end Phi44Eps.Proofs.ClosePoints
