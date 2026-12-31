module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingStatements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Phi44Eps.Proofs.S1112.Shifted.Series
import Phi44Eps.Proofs.S1112.Shifted.Spread

/-!
# The measure `𝒩_{s,r}`

`spreadLawTransform_of` proves `SpreadLawTransform.Stmt` (paper `paper/phi44eps.tex`, lines 4411–4415): the exponential series of the measure `∫_s^r 𝒫_t * Q_t dt/t` has the total mass `(r/s)^{αy_*}` and the Fourier transform
`exp(∫_s^r Q̂_t 𝒫̂_t dt/t)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs

open Shifted

private theorem spreadDensity_neg {ε s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (he : ∀ t : ℝ, 0 < t → IsEvenMeasure (fixedCutCov ε t)) (x : Space) :
    spreadDensity ε s r (-x) = spreadDensity ε s r x := by
  rw [spreadDensity, spreadDensity, intervalIntegral.integral_of_le hsr, intervalIntegral.integral_of_le hsr]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have hc : Continuous fun y : Space => cutDensity ε t (-x - y) := by unfold cutDensity spaceHeatKernel; fun_prop
  have h1 : ∫ y, cutDensity ε t (-x - y) ∂(fixedCutCov ε t).map (fun y => -y) = ∫ y, cutDensity ε t (-x - -y) ∂fixedCutCov ε t := integral_map (by fun_prop) hc.aestronglyMeasurable
  rw [show (fixedCutCov ε t).map (fun y => -y) = fixedCutCov ε t from he t (hs.trans ht.1)] at h1
  have h2 (y : Space) : cutDensity ε t (-x - -y) = cutDensity ε t (x - y) := by
    rw [cutDensity, cutDensity, spaceHeatKernel, spaceHeatKernel, ← neg_sub', norm_neg]
  simp only [h1, h2]

private theorem isEven_withDensity {f : Space → ℝ} (h : ∀ x, f (-x) = f x) : IsEvenMeasure ((volume : Measure Space).withDensity fun x => ENNReal.ofReal (f x)) := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS), withDensity_apply _ hS, ← lintegral_indicator (measurable_neg hS), ← lintegral_indicator hS,
    ← lintegral_neg_eq_self (S.indicator fun x => ENNReal.ofReal (f x))]
  refine lintegral_congr fun x => ?_
  by_cases hx : -x ∈ S
  · rw [indicator_of_mem (show x ∈ (fun x => -x) ⁻¹' S from hx), indicator_of_mem hx, h]
  · rw [indicator_of_notMem (show x ∉ (fun x => -x) ⁻¹' S from hx), indicator_of_notMem hx]

/-- **The transform of `𝒩_{s,r}`** (lines 4411–4415). -/
theorem spreadLawTransform_of (_h1 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt) (h2 : Phi44Eps.CutoffFixedPointData.partMass.Stmt)
    (_h3 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h4 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (h5 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt)
    (_h6 : Phi44Eps.LimitCovariance.Stmt) : Phi44Eps.SpreadLawTransform.Stmt := by
  obtain ⟨C, ε₁, hε₁, H2⟩ := h2
  obtain ⟨ε₂, hε₂, H4⟩ := h4
  obtain ⟨ε₃, hε₃, H5⟩ := h5
  refine ⟨min (min ε₁ (min ε₂ ε₃)) 1, by positivity, fun ε h0 hlt s r hs hsr => ?_⟩
  obtain ⟨⟨e1, e2, e3⟩, e4⟩ : (ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃) ∧ ε < 1 := by simpa only [lt_min_iff] using hlt
  obtain ⟨y1, -, -, hP, -, Hr⟩ := H2 ε h0 e1
  have hd {t : ℝ} (ht : 0 < t) : 0 < cutMass ε t := div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg (by linarith) (hd one_pos).le
  have he (t : ℝ) (ht : 0 < t) : IsEvenMeasure (fixedCutCov ε t) := (H4 ε h0 e2 t ht).1
  have hr := hs.trans hsr
  -- the measure `∫_s^r 𝒫_t * Q_t dt/t`
  have hi := integrable_spreadDensity hχ h0.le e4 hs hsr
  have hn := spreadDensity_nonneg h0.le e4 hs hsr
  obtain ⟨ν, hν⟩ : ∃ ν : Measure Space, ν = volume.withDensity fun x => ENNReal.ofReal (spreadDensity ε s r x) := ⟨_, rfl⟩
  have hfin : IsFiniteMeasure ν := hν ▸ isFiniteMeasure_withDensity_ofReal hi.2
  have heven : IsEvenMeasure ν := hν ▸ isEven_withDensity (spreadDensity_neg hs hsr.le he)
  have hF (q : Space) : measureFourier ν q = ∫ t in s..r, cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t := by
    rw [← integral_cos_spreadDensity hχ h0.le e4 hs hsr q, measureFourier, hν,
      integral_withDensity_eq_integral_toReal_smul₀ hi.1.aemeasurable.ennreal_ofReal (.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hn x), smul_eq_mul, mul_comm]
  have hzero (μ : Measure Space) : measureFourier μ 0 = μ.real univ := by simp [measureFourier]
  have hm : ν.real univ = alphaExp ε * fixedMass ε * Real.log (r / s) := by
    rw [← hzero, hF, ← integral_one_div_of_pos hs hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 : 0 < t := hs.trans_le (uIcc_of_le hsr.le ▸ ht).1
    have hdt := hd ht0
    simp only [hzero, measureReal_def, (Hr t ht0).1, ENNReal.toReal_ofReal (div_nonneg (by linarith : 0 ≤ fixedMass ε) hdt.le), cutDensityFourier, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp
  -- the exponential series
  have hexp (x : ℝ) : HasSum (fun j : ℕ => (j.factorial : ℝ)⁻¹ * x ^ j) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).congr_fun fun j => by rw [div_eq_inv_mul]
  have hc (j : ℕ) : 0 ≤ (j.factorial : ℝ)⁻¹ := by positivity
  have hlaw : spreadLaw ε s r = Measure.sum fun j : ℕ => ENNReal.ofReal ((j.factorial : ℝ)⁻¹) • convPow ν j := by rw [hν]; rfl
  have hmass := series_univ ν hc (fun j => j) (hexp (ν.real univ))
  have hfin' : IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal ((j.factorial : ℝ)⁻¹) • convPow ν j) := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨?_, fun q => ⟨?_, ?_⟩⟩
  · rw [hlaw, hmass, hm, Real.rpow_def_of_pos (div_pos hr hs), mul_comm (Real.log _)]
  · refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have ht0 : 0 < t := hs.trans_le (uIcc_of_le hsr.le ▸ ht).1
    have k1 : ContinuousAt (fun t => measureFourier (fixedCutCov ε t) q) t := ((H5 ε h0 e3 t ht0).1 q).continuousAt
    have k2 : ContinuousAt (fun t => cutDensityFourier ε t q) t := by
      unfold cutDensityFourier cutMass
      exact (continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (.inl ht0.ne')).div_const _)).mul (by fun_prop)
    exact ((k2.mul k1).div continuousAt_id ht0.ne').continuousWithinAt
  · rw [hlaw, ← hF q]
    exact (hasSum_series_fourier ν heven hc (fun j => j) hfin' q).unique (hexp _)

end Phi44Eps.Proofs
