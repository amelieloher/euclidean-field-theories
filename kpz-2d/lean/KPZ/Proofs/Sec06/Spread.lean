module

import KPZ.Proofs.Sec05.Energy.Stationary
public import KPZ.Statements.Sec06.Spread
import KPZ.Proofs.Sec05.Value.Thermal
import KPZ.Proofs.Sec05.Value.Heat
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The spread identities of Lemma 6.1, from the lifted second moment and the
derivative of the stationary expected smoothed height. -/

open Filter MeasureTheory Set
open scoped ENNReal Laplacian Topology

namespace KPZ

open Foundations ValueProof

private theorem spread_measurable_height (s : ℝ) :
    Measurable (fun h : Height => smoothedHeight s h 0) :=
  maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

private theorem spread_measurable_integral {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) :
    Measurable (fun ν : Measure α => ∫ y, f y ∂ν) := by
  have he (ν : Measure α) :
      (∫ y, f y ∂ν) = (∫⁻ y, ENNReal.ofReal (f y) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable
  simp only [he]
  exact (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal

private theorem spread_measurable_squared_norm :
    Measurable (fun y : Plane => ‖y‖ ^ (2 : ℕ)) :=
  ((continuous_norm : Continuous (fun y : Plane => ‖y‖)).measurable).pow_const (2 : ℕ)

private theorem spread_measurable_moment (s : ℝ) :
    Measurable (fun h : Height => ∫ y, ‖y‖ ^ 2 / (2 * s) ∂maximiser s h 0) := by
  simp only [integral_div]
  have hi : Measurable (fun ν : Measure Plane => ∫ y, ‖y‖ ^ 2 ∂ν) :=
    spread_measurable_integral spread_measurable_squared_norm (fun y => sq_nonneg ‖y‖)
  exact (hi.comp (KPZ.Energy.measurable_maximiser_fixed s)).div_const (2 * s)

public theorem spreadEqSmoothedHeightDifference : SpreadEqSmoothedHeightDifference.Stmt := by
  intro η d v l hd hd1 hv hl1 hlt μ hμ
  let _ : IsProbabilityMeasure μ := hμ.1
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd1).trans_eq ENNReal.ofReal_one).trans hl1
  have hl : 0 < l := zero_lt_one.trans_le hl1
  let B (s : ℝ) (h : Height) := ∫ y, ‖y‖ ^ 2 / (2 * s) ∂maximiser s h 0
  let G (s : ℝ) (h : Height) := ‖gradient (smoothedHeight s h) 0‖ ^ 2
  let D (s : ℝ) (h : Height) := (B s h - 1) / s
  let M (h : Height) := 1 + Real.exp (2 * osc h)
  have hM : Integrable M μ := (integrable_const (1 : ℝ)).add
    (integrable_exp_osc stationaryMoments hd hv.le hdl hlt hμ (by norm_num))
  have ho := integrable_osc stationaryMoments hd hv.le hdl hlt hμ
  have hF {s : ℝ} (hs : 0 < s) := integrable_smoothed hl hlt hμ.2.1 ho hs
  have hC {h : Height} (hh : IsPeriodic l h ∧ cellMean l h = 0) (x : Plane) :
      |h x| ≤ osc h := by
    simpa only [center_eq hh.2] using Tools.abs_center_le_osc hl hlt hh.1 x
  have hpoint {h : Height} (hh : IsPeriodic l h ∧ cellMean l h = 0) {s : ℝ} (hs : 0 < s) :
      Integrable (fun y : Plane => ‖y‖ ^ 2 / (2 * s)) (maximiser s h 0) ∧
      HasDerivAt (fun r => smoothedHeight r h 0) (D s h) s ∧ ‖D s h‖ ≤ M h / s := by
    have hc := smoothedHeightCalculus h ⟨osc h, hC hh⟩ s hs
    obtain ⟨hi, he⟩ := hc.2.2.2.2.2.2.1 0
    simp only [sub_zero] at hi he
    have hD : D s h =
        (Δ (smoothedHeight s h) 0 + ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2) / 2 := by
      unfold D B
      rw [integral_div, he]
      field_simp [hs.ne']
      ring
    rw [hD]
    exact ⟨hi.div_const _, hc.2.2.2.2.1 0, (smoothed_jet_bounds hs (hC hh) 0).2⟩
  have hDm (s : ℝ) : Measurable (D s) :=
    ((spread_measurable_moment s).sub_const 1).div_const s
  have hDi (s : ℝ) (hs : 0 < s) : Integrable (D s) μ :=
    (hM.div_const s).mono' (hDm s).aestronglyMeasurable
      (hμ.2.1.mono fun _ hh => (hpoint hh hs).2.2)
  have hBi (s : ℝ) (hs : 0 < s) : Integrable (B s) μ := by
    have he (h : Height) : D s h * s + 1 = B s h := by
      unfold D
      rw [div_mul_cancel₀ _ hs.ne', sub_add_cancel]
    exact (((hDi s hs).mul_const s).add (integrable_const (1 : ℝ))).congr
      (Eventually.of_forall he)
  have hder (s : ℝ) (hs : 0 < s) :
      HasDerivAt (expectedHeight μ) (∫ h, D s h ∂μ) s := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r (h : Height) => smoothedHeight r h 0) (F' := D)
      (s := Ioi (s / 2)) (bound := fun h => M h / (s / 2))
      (Ioi_mem_nhds (by linarith only [hs]))
      (Eventually.of_forall fun r => (spread_measurable_height r).aestronglyMeasurable)
      (hF hs) (hDm s).aestronglyMeasurable ?_ (hM.div_const _) ?_).2
    · filter_upwards [hμ.2.1] with h hh r hr
      have hp : 0 < s / 2 := by positivity
      exact ((hpoint hh (hp.trans hr)).2.2).trans
        (div_le_div_of_nonneg_left (by unfold M; positivity) hp hr.le)
    · filter_upwards [hμ.2.1] with h hh r hr
      exact (hpoint hh ((by positivity : 0 < s / 2).trans hr)).2.1
  have hgrad (s : ℝ) (hs : 0 < s) :
      Integrable (G s) μ ∧ HasDerivAt (expectedHeight μ) ((∫ h, G s h ∂μ) / 2) s := by
    simpa only [G, gradient, LinearIsometryEquiv.norm_map] using
      expectedHeight_derivative stationaryInvariance stationaryMoments hd hv.le hdl hlt hμ hs
  have hEq (s : ℝ) (hs : 0 < s) :
      (∫ h, D s h ∂μ) = (∫ h, G s h ∂μ) / 2 :=
    (hder s hs).unique (hgrad s hs).2
  have hE (s : ℝ) (hs : 0 < s) :
      (∫ h, B s h ∂μ) / s = 1 / s + (∫ h, D s h ∂μ) := by
    rw [show (∫ h, D s h ∂μ) = ((∫ h, B s h ∂μ) - 1) / s by
      unfold D
      rw [integral_div, integral_sub (hBi s hs) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]]
    rw [sub_div]
    ring
  have hIc : uIcc (1 : ℝ) 2 = Icc 1 2 := uIcc_of_le (by norm_num)
  have hiD : IntervalIntegrable (fun s => ∫ h, D s h ∂μ) volume 1 2 := by
    apply (intervalIntegrable_congr (g := fun s => deriv (expectedHeight μ) s) ?_).mpr
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      change Integrable (deriv (expectedHeight μ)) (volume.restrict (Icc 1 2))
      apply Integrable.of_bound (measurable_deriv (expectedHeight μ)).aestronglyMeasurable
        (∫ h, M h ∂μ)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hp : 0 < s := zero_lt_one.trans_le hs.1
      rw [(hder s hp).deriv]
      refine norm_integral_le_of_norm_le hM (hμ.2.1.mono fun h hh => ?_)
      exact ((hpoint hh hp).2.2).trans (div_le_self (by unfold M; positivity) hs.1)
    · intro s hs
      have hp : 0 < s := zero_lt_one.trans_le (show s ∈ Icc (1 : ℝ) 2 from
        by rw [← hIc]; exact uIoc_subset_uIcc hs).1
      exact (hder s hp).deriv.symm
  have hiG : IntervalIntegrable (fun s => ∫ h, G s h ∂μ) volume 1 2 := by
    apply (hiD.const_mul 2).congr
    intro s hs
    have hp : 0 < s := zero_lt_one.trans_le (show s ∈ Icc (1 : ℝ) 2 from
      by rw [← hIc]; exact uIoc_subset_uIcc hs).1
    change 2 * (∫ h, D s h ∂μ) = ∫ h, G s h ∂μ
    rw [hEq s hp]
    ring
  have hiInv : IntervalIntegrable (fun s : ℝ => 1 / s) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [hIc]
    exact continuousOn_const.div continuousOn_id (fun s hs => (zero_lt_one.trans_le hs.1).ne')
  have hiB : IntervalIntegrable (fun s => (∫ h, B s h ∂μ) / s) volume 1 2 := by
    apply (hiInv.add hiD).congr
    intro s hs
    have hp : 0 < s := zero_lt_one.trans_le (show s ∈ Icc (1 : ℝ) 2 from
      by rw [← hIc]; exact uIoc_subset_uIcc hs).1
    exact (hE s hp).symm
  have hFTC : (∫ s in (1 : ℝ)..2, ∫ h, D s h ∂μ) =
      ∫ h, (smoothedHeight 2 h 0 - smoothedHeight 1 h 0) ∂μ := by
    rw [integral_sub (hF (by norm_num)) (hF (by norm_num))]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hder s (zero_lt_one.trans_le (show s ∈ Icc (1 : ℝ) 2 from hIc ▸ hs).1)) hiD
  have hsplit : (∫ s in (1 : ℝ)..2, (∫ h, B s h ∂μ) / s) =
      Real.log 2 + ∫ s in (1 : ℝ)..2, ∫ h, D s h ∂μ := by
    calc
      _ = ∫ s in (1 : ℝ)..2, (1 / s + ∫ h, D s h ∂μ) :=
        intervalIntegral.integral_congr (fun s hs => hE s
          (zero_lt_one.trans_le (show s ∈ Icc (1 : ℝ) 2 from hIc ▸ hs).1))
      _ = _ := by
        rw [intervalIntegral.integral_add hiInv hiD, integral_one_div]
        · norm_num
        · rw [hIc]
          norm_num
  have hsplitG : (∫ s in (1 : ℝ)..2, ∫ h, D s h ∂μ) =
      (∫ s in (1 : ℝ)..2, ∫ h, G s h ∂μ) / 2 := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr (fun s hs => hEq s
      (zero_lt_one.trans_le (show s ∈ Icc (1 : ℝ) 2 from hIc ▸ hs).1))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hid : spread μ = 1 + (∫ s in (1 : ℝ)..2, ∫ h, D s h ∂μ) / Real.log 2 := by
    change (Real.log 2)⁻¹ * (∫ s in (1 : ℝ)..2, (∫ h, B s h ∂μ) / s) = _
    rw [hsplit, mul_add, inv_mul_cancel₀ hlog.ne', div_eq_inv_mul]
  have hidG : spread μ = 1 + (∫ s in (1 : ℝ)..2, ∫ h, G s h ∂μ) / (2 * Real.log 2) := by
    rw [hid, hsplitG, div_div]
  refine ⟨fun s hs => ⟨hμ.2.1.mono (fun _ hh => (hpoint hh (zero_lt_one.trans_le hs.1)).1),
      hBi s (zero_lt_one.trans_le hs.1)⟩, hiB,
    (hF (by norm_num)).sub (hF (by norm_num)), fun s hs => (hgrad s (zero_lt_one.trans_le hs.1)).1,
    hiG, hFTC ▸ hid, hidG, ?_⟩
  rw [hidG]
  apply le_add_of_nonneg_right
  apply div_nonneg _ (by positivity)
  exact intervalIntegral.integral_nonneg (by norm_num) (fun s _ =>
    integral_nonneg (fun h => sq_nonneg ‖gradient (smoothedHeight s h) 0‖))

end KPZ
