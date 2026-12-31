module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec10.Decay
public import KPZ.Statements.Sec10.BoundedInput
import KPZ.Proofs.Sec08.Decay.Bound
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Foundations.MeasurementIntegrals
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec06.OneStep.Units
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec06.Covariance.Units
import KPZ.Proofs.Common.Moments

/-! Lemma 8.12.

Use units of length one eighth and apply the bounded-period argument. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Foundations

private theorem decay_covariance_measurable {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Height × Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    StronglyMeasurable (fun h => cov[fun ω => X (h, ω), fun ω => Y (h, ω); P]) := by
  unfold covariance
  have hx := hX.stronglyMeasurable.integral_prod_right' (ν := P)
  have hy := hY.stronglyMeasurable.integral_prod_right' (ν := P)
  exact ((hX.stronglyMeasurable.sub (hx.comp_measurable measurable_fst)).mul
    (hY.stronglyMeasurable.sub (hy.comp_measurable measurable_fst))).integral_prod_right'

public theorem boundedCovarianceDecay_of (h : BoundedStationaryInput.Stmt) :
    BoundedCovarianceDecay.Stmt := by
  intro η C₀ p hC₀ hp
  obtain ⟨C, hC, hscaled⟩ := Decay.scaled_bound h η C₀ p hC₀ hp
  refine ⟨C, hC, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ d v hw hd μ hμ t ht z
  have hdpos := hw.d_pos
  have hv := hw.v_pos
  have hlpos : 0 < l := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd).trans hl
  let : IsProbabilityMeasure μ := hμ.1
  have hV := ((stationaryMeasurementIntegrals η Ω P l ξ hξ hl hlt d ⟨hdpos, hd⟩
    v hv μ hμ).1 t ht.1 1 one_pos).1
  refine ⟨hV, (KPZ.frozen_covariance_pair (hV 0) (hV z)).1, ?_⟩
  by_cases ht0 : t = 0
  · subst t
    have hz (g : Height) (ω : Ω) : flow η d v ξ 0 0 g ω = g := by
      have he : evolve η d v ξ 0 0 g ω = (g : Plane → ℝ) := by
        funext x
        simp [evolve]
      rw [flow, he]
      exact ContinuousMap.ext (congrFun (toHeight_of_continuous g.continuous))
    simp only [stationaryMeanCovariance, hz, covariance_const_left, integral_zero, abs_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg (by positivity [Metric.infDist_nonneg (s := lattice l) (x := z)]) _)
  let a : ℝ := 1 / 8
  let L := l / ENNReal.ofReal a
  let b := (1 : ℝ) / a ^ 2
  let u := t / a ^ 2
  let w : Plane := a⁻¹ • z
  let F : Height → Height := fun g => g.comp ⟨fun x => a • x, continuous_const_smul a⟩
  let ζ : NoiseSpace L → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  have ha : 0 < a := by norm_num [a]
  have hF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  have hlL : 8 ≤ L := by
    have hh := ENNReal.div_le_div_right hl (ENNReal.ofReal a)
    have he : ENNReal.ofReal ((1 : ℝ) / a) = 8 := by norm_num [a]
    rw [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_one] at he
    simpa only [he] using hh
  have hLt : L < ⊤ := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  have hdL : ENNReal.ofReal (d / a) ≤ L := by
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  have hζ : IsRegularWhiteNoise L ζ P := by
    obtain ⟨hS, hmap⟩ := (spaceTimeMaps l hlpos).2.2 a ha
    exact (mapNoise_isWhiteNoise l L _ _ hS (by positivity) hmap Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have hμL : IsStationaryLaw η (d / a) v L (μ.map F) :=
    stationaryUnits η d v l hdpos hv.le hdl hlt μ hμ a ha
  have hu : u ∈ Ioc (0 : ℝ) 64 := by
    constructor
    · exact div_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (sq_pos_of_pos ha)
    · apply (div_le_iff₀ (sq_pos_of_pos ha)).2
      simpa only [a, show 64 * (1 / 8 : ℝ) ^ 2 = 1 by norm_num] using ht.2
  have hb : b ∈ Icc (1 : ℝ) 64 := by norm_num [b, a]
  have hw' : a • w = z := by
    change a • a⁻¹ • z = z
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hflow := (flowTransform η d v l hdpos hv.le hdl hlt Ω P ξ hξ 0 t ht.1).2.2 a ha
  have hs (g : Height) (hg : IsPeriodic l g) (x : Plane) :
      (fun ω => smoothedHeight b (flow η (d / a) v ζ 0 u (F g) ω) x)
        =ᵐ[P] fun ω => smoothedHeight 1 (flow η d v ξ 0 t g ω) (a • x) := by
    filter_upwards [hflow] with ω hω
    have he := hω g hg
    rw [zero_div] at he
    change flow η (d / a) v ζ 0 u (F g) ω = F (flow η d v ξ 0 t g ω) at he
    rw [he]
    exact (KPZ.CovarianceExpansion.smooth_rescale ha one_pos _ x).symm
  have hM (x : Plane) : Measurable (fun q : Height × Ω =>
      smoothedHeight b (flow η (d / a) v ζ 0 u q.1 q.2) x) :=
    (maximiserMeasurable.1.comp ((measurable_const.prodMk
      (StationaryProof.measurable_flow (η := η) (div_pos hdpos ha) hv.le hdL hζ hu.1.le)).prodMk
        measurable_const))
  have hcov : stationaryMeanCovariance η (d / a) v (μ.map F) P ζ u b 0 w =
      stationaryMeanCovariance η d v μ P ξ t 1 0 z := by
    simp only [stationaryMeanCovariance]
    rw [integral_map hF.aemeasurable (decay_covariance_measurable (hM 0) (hM w)).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hμ.2.1] with g hg
    simpa only [Function.comp_apply, smul_zero, hw'] using
      KPZ.covariance_congr_ae (hs g hg.1 0) (hs g hg.1 w)
  have hdist : torusNorm l z ≤ torusNorm L w := by
    nth_rw 1 [← hw']
    rw [OneStep.torusNorm_rescale l ha]
    exact mul_le_of_le_one_left Metric.infDist_nonneg (by norm_num [a])
  have hr : 0 < 1 + torusNorm l z :=
    add_pos_of_pos_of_nonneg one_pos Metric.infDist_nonneg
  have hcut : d / a ≤ 8 := by
    apply (div_le_iff₀ ha).2
    simpa only [a, show 8 * (1 / 8 : ℝ) = 1 by norm_num] using hd
  rw [← hcov]
  exact (hscaled L hlL hLt Ω P ζ hζ (d / a) v (hw.div_left ha (by norm_num [a]))
    hcut hdL _ hμL u b hu hb w).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr (add_le_add le_rfl hdist) (neg_nonpos.mpr hp.le)) hC.le)

end KPZ
