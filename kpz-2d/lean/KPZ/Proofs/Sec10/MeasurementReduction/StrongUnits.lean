module

public import KPZ.Statements.Sec10.MeasurementReduction
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Sec05.Value.Thermal
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Spatial
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import Mathlib.MeasureTheory.Measure.GiryMonad
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.CellDilation

/-! The three measurement identities in observation units, Section 10.6. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations
namespace MeasurementReduction

private noncomputable def dilate (a : ℝ) (h : Height) : Height :=
  h.comp ⟨fun x => a • x, by fun_prop⟩

private theorem measurable_dilate (a : ℝ) : Measurable (dilate a) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem smoothed_dilate {a : ℝ} (ha : 0 < a) (h : Height) (x : Plane) :
    smoothedHeight 1 (dilate a h) x = smoothedHeight (a ^ 2) h (a • x) := by
  let g (z : Plane) := heatKernel (a ^ 2) (a • x - z) * Real.exp (h z)
  have he (z : Plane) : heatKernel 1 (x - z) * Real.exp (dilate a h z) = a ^ 2 * g (a • z) := by
    have hk : heatKernel 1 (x - z) = a ^ 2 * heatKernel (a ^ 2) (a • (x - z)) := by
      unfold heatKernel
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      have harg : -(a * ‖x - z‖) ^ 2 / (2 * a ^ 2) = -‖x - z‖ ^ 2 / (2 * 1) := by
        field_simp [ha.ne']
      rw [harg, ← mul_assoc]
      congr 1
      field_simp [ha.ne', Real.pi_ne_zero]
    rw [hk, smul_sub]
    change (_ * _) * Real.exp (h (a • z)) = _ * (_ * Real.exp (h (a • z)))
    rw [mul_assoc]
  unfold smoothedHeight
  rw [funext he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

private theorem measurable_maximiser_sq :
    Measurable (fun p : ℝ × Height => ∫ x, ‖x‖ ^ 2 ∂maximiser p.1 p.2 0) := by
  have hk : Measurable (fun p : (ℝ × Height) × Plane => maximiser p.1.1 p.1.2 p.2) :=
    maximiserMeasurable.2.1
  have hj : Measurable (fun p : ℝ × Height => (p, (0 : Plane))) :=
    measurable_id.prodMk measurable_const
  have hm := hk.comp hj
  have hq : Measurable (fun x : Plane => ENNReal.ofReal (‖x‖ ^ 2)) := by fun_prop
  have he (p : ℝ × Height) := integral_eq_lintegral_of_nonneg_ae
    (μ := maximiser p.1 p.2 0) (ae_of_all _ fun x => sq_nonneg ‖x‖)
    ((continuous_norm.pow 2).measurable.aestronglyMeasurable :
      AEStronglyMeasurable (fun x : Plane => ‖x‖ ^ 2) _)
  rw [funext he]
  exact ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hq).comp hm)

private theorem maximiser_sq_bound {s U : ℝ} (hs : 0 < s) (hU : s ≤ U)
    {h : Height} {A : ℝ} (hA : ∀ x, |h x| ≤ A) :
    Integrable (fun x : Plane => ‖x‖ ^ 2) (maximiser s h 0) ∧
      (∫ x, ‖x‖ ^ 2 ∂maximiser s h 0) ≤
        (U / s) * Real.exp (2 * A) * ∫ x, heatKernel U (-x) * ‖x‖ ^ 2 := by
  have hB := HeightHeat.heatAverage_bounds hs (h.continuous.measurable.exp)
    (fun x => Real.exp_le_exp.mpr (abs_le.mp (hA x)).1)
    (fun x => Real.exp_le_exp.mpr (abs_le.mp (hA x)).2) 0
  have hpos := (Real.exp_pos _).trans_le hB.1
  have hsm : -A ≤ smoothedHeight s h 0 := by
    change -A ≤ Real.log (HeightHeat.heatAverage s (fun y => Real.exp (h y)) 0)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hB.1
  have hheat (x : Plane) : heatKernel s (-x) ≤ (U / s) * heatKernel U (-x) := by
    have hp := hs.trans_le hU
    unfold heatKernel
    rw [← mul_assoc, show U / s * (2 * Real.pi * U)⁻¹ = (2 * Real.pi * s)⁻¹ by
      field_simp [hs.ne', hp.ne', Real.pi_ne_zero]]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hU (by norm_num))
  let M := (U / s) * Real.exp (2 * A)
  let f (x : Plane) := heatKernel s (0 - x) * Real.exp (h x - smoothedHeight s h 0)
  have hfm : Measurable f := by unfold f heatKernel; fun_prop
  have hfn (x : Plane) : 0 ≤ f x :=
    mul_nonneg (resolvent_heatKernel_nonneg hs.le _) (Real.exp_pos _).le
  have hle (x : Plane) : f x * ‖x‖ ^ 2 ≤ M * (heatKernel U (-x) * ‖x‖ ^ 2) := by
    have he := Real.exp_le_exp.mpr (show h x - smoothedHeight s h 0 ≤ 2 * A by
      linarith only [(abs_le.mp (hA x)).2, hsm])
    have hh := mul_le_mul (hheat x) he (Real.exp_pos _).le
      (show 0 ≤ U / s * heatKernel U (-x) from
        mul_nonneg (div_nonneg (hs.le.trans hU) hs.le) (resolvent_heatKernel_nonneg (hs.le.trans hU) _))
    rw [← zero_sub x] at hh
    dsimp only [f, M]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
      _ = _ := by rw [zero_sub]; ring
  have hi' := HeightHeat.heatAverage_normsq_integrable (hs.trans_le hU)
    (measurable_const (a := (1 : ℝ))) (B := 1) (fun _ => by norm_num) (0 : Plane)
  have hi : Integrable (fun x => heatKernel U (-x) * ‖x‖ ^ 2) := by
    simpa only [zero_sub, sub_zero, mul_one] using hi'
  have hfi : Integrable (fun x => f x * ‖x‖ ^ 2) :=
    (hi.const_mul M).mono ((hfm.mul (continuous_norm.pow 2).measurable).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hfn x) (sq_nonneg _)), Real.norm_eq_abs]
        exact (hle x).trans (le_abs_self _))
  have hd : maximiser s h 0 = volume.withDensity (fun x => ENNReal.ofReal (f x)) := rfl
  have hpos' := ae_of_all (volume : Measure Plane) (fun (x : Plane) =>
    ENNReal.ofReal_lt_top (r := f x))
  rw [hd]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hfm.ennreal_ofReal hpos']
    simpa only [ENNReal.toReal_ofReal (hfn _), smul_eq_mul] using hfi
  · rw [integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal hpos', ← integral_const_mul]
    simpa only [ENNReal.toReal_ofReal (hfn _), smul_eq_mul] using
      integral_mono hfi (hi.const_mul M) hle

private theorem scaled_maximiser_integral {T a s : ℝ} (ha : 0 < a) (haT : a ^ 2 = T)
    (hs : 0 < s) (h : Height) :
    (∫ x, ‖x‖ ^ 2 / (2 * s) ∂maximiser s (dilate a h) 0) =
      ∫ x, ‖x‖ ^ 2 / (2 * T * s) ∂maximiser (T * s) h 0 := by
  have hT : 0 < T := haT ▸ sq_pos_of_pos ha
  have hm := OneStep.maximiser_rescale ha (mul_pos hT hs) h
  have ht : T * s / a ^ 2 = s := by rw [haT]; field_simp
  rw [ht] at hm
  change _ = maximiser s (dilate a h) 0 at hm
  rw [← hm, integral_map (by fun_prop : AEMeasurable (fun x : Plane => a⁻¹ • x) _)
    (by fun_prop : AEStronglyMeasurable (fun x : Plane => ‖x‖ ^ 2 / (2 * s)) _)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ‖a⁻¹ • x‖ ^ 2 / (2 * s) = ‖x‖ ^ 2 / (2 * T * s)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_pow, inv_pow, haT]
    field_simp [hT.ne', hs.ne']

private theorem spread_dilate {μ : Measure Height} {T a : ℝ} (ha : 0 < a) (haT : a ^ 2 = T) :
    spread (μ.map (dilate a)) = (Real.log 2)⁻¹ * (∫ s in (1 : ℝ)..2,
      (∫ h, ∫ x, ‖x‖ ^ 2 / (2 * T * s) ∂maximiser (T * s) h 0 ∂μ) / s) := by
  unfold spread
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
  have hspos := zero_lt_one.trans_le hs.1
  have hm : Measurable (fun h : Height => ∫ x, ‖x‖ ^ 2 / (2 * s) ∂maximiser s h 0) := by
    simp_rw [integral_div]
    exact (measurable_maximiser_sq.comp (measurable_const.prodMk measurable_id)).div_const _
  dsimp only
  rw [integral_map (measurable_dilate a).aemeasurable hm.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun h => scaled_maximiser_integral ha haT hspos h

private theorem spread_integrability {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {T : ℝ} (hT : 0 < T) :
    (∀ s ∈ Icc (1 : ℝ) 2,
      (∀ᵐ h : Height ∂μ, Integrable (fun x => ‖x‖ ^ 2) (maximiser (T * s) h 0)) ∧
      Integrable (fun h : Height => ∫ x, ‖x‖ ^ 2 ∂maximiser (T * s) h 0) μ) ∧
    IntervalIntegrable (fun s => (∫ h, ∫ x, ‖x‖ ^ 2 / (2 * T * s)
      ∂maximiser (T * s) h 0 ∂μ) / s) volume 1 2 := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let K := ∫ x : Plane, heatKernel (2 * T) (-x) * ‖x‖ ^ 2
  have hK : 0 ≤ K := integral_nonneg fun x =>
    mul_nonneg (resolvent_heatKernel_nonneg (by positivity) _) (sq_nonneg ‖x‖)
  let j (p : ℝ × Height) := (T * p.1, p.2)
  have hj : Measurable j := by dsimp only [j]; fun_prop
  let M := (fun p : ℝ × Height => ∫ x, ‖x‖ ^ 2 ∂maximiser p.1 p.2 0) ∘ j
  have hM : Measurable M := by
    exact measurable_maximiser_sq.comp hj
  let E (h : Height) := 2 * K * Real.exp (2 * osc h)
  have hEi : Integrable E μ :=
    (ValueProof.integrable_exp_osc stationaryMoments hd hv hdl hlt hμ
      (p := 2) (by norm_num)).const_mul _
  have hEs (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) : ∀ᵐ h : Height ∂μ,
      Integrable (fun x : Plane => ‖x‖ ^ 2) (maximiser (T * s) h 0) ∧ |M (s, h)| ≤ E h := by
    have hspos := zero_lt_one.trans_le hs.1
    filter_upwards [hμ.2.1] with h hh
    have hosc (x : Plane) : |h x| ≤ osc h := by
      have hh' := Tools.abs_center_le_osc hl hlt hh.1 x
      change |h x - cellMean l h| ≤ osc h at hh'
      simpa only [hh.2, sub_zero] using hh'
    obtain ⟨hi, hbound⟩ := maximiser_sq_bound (mul_pos hT hspos)
      (mul_le_mul_of_nonneg_left hs.2 hT.le) hosc
    refine ⟨hi, ?_⟩
    have hn : 0 ≤ M (s, h) := integral_nonneg fun _ => sq_nonneg _
    rw [abs_of_nonneg hn]
    rw [mul_comm T 2] at hbound
    refine hbound.trans ?_
    have hle : 2 * T / (T * s) ≤ 2 := by
      apply (div_le_iff₀ (mul_pos hT hspos)).2
      nlinarith only [mul_le_mul_of_nonneg_left hs.1 hT.le]
    dsimp only [E]
    calc
      _ ≤ 2 * Real.exp (2 * osc h) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) hK
      _ = _ := by ring
  have hMi (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) : Integrable (M ∘ Prod.mk s) μ := by
    have hm : Measurable (M ∘ Prod.mk s) := hM.comp (measurable_const.prodMk measurable_id)
    exact hEi.mono' hm.aestronglyMeasurable
      ((hEs s hs).mono fun _ hh => by rw [Real.norm_eq_abs]; exact hh.2)
  refine ⟨fun s hs => ⟨(hEs s hs).mono fun _ hh => hh.1, hMi s hs⟩, ?_⟩
  let N := fun s => (∫ h, M (s, h) ∂μ) / (2 * T * s) / s
  have hNm : Measurable N :=
    (((hM.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable).div
      (measurable_const.mul measurable_id)).div measurable_id
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have he : (fun s => (∫ h, ∫ x, ‖x‖ ^ 2 / (2 * T * s) ∂maximiser (T * s) h 0 ∂μ) / s) = N := by
    funext s
    simp only [N, M, j, Function.comp_apply, integral_div]
  rw [he]
  refine Integrable.of_bound hNm.aestronglyMeasurable ((∫ h, E h ∂μ) / (2 * T)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hspos := zero_lt_one.trans_le hs.1
  have hnon : 0 ≤ ∫ h, M (s, h) ∂μ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hle : (∫ h, M (s, h) ∂μ) ≤ ∫ h, E h ∂μ :=
    integral_mono_ae (hMi s hs) hEi ((hEs s hs).mono fun _ hh => (le_abs_self _).trans hh.2)
  have hT2 : 0 < 2 * T := by positivity
  have hden := mul_le_mul_of_nonneg_left hs.1 hT2.le
  rw [Real.norm_of_nonneg (show 0 ≤ N s from div_nonneg
    (div_nonneg hnon (mul_nonneg hT2.le hspos.le)) hspos.le)]
  calc
    N s ≤ (∫ h, M (s, h) ∂μ) / (2 * T * s) := by
      apply div_le_self (div_nonneg hnon (mul_nonneg hT2.le hspos.le)) hs.1
    _ ≤ (∫ h, M (s, h) ∂μ) / (2 * T) :=
      div_le_div_of_nonneg_left hnon hT2 (by simpa only [mul_one] using hden)
    _ ≤ _ := div_le_div_of_nonneg_right hle hT2.le

private theorem period_dilate {l : ℝ≥0∞} {a : ℝ} (ha : 0 < a) {h : Height}
    (hh : IsPeriodic l h) : IsPeriodic (l / ENNReal.ofReal a) (dilate a h) := by
  intro β hβ x
  have he : a • β ∈ lattice l := by
    obtain ⟨k, rfl⟩ := hβ
    refine ⟨k, ?_⟩
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
    field_simp
  change h (a • (x + β)) = h (a • x)
  rw [smul_add, hh _ he]

private theorem measurable_cell_readout (l : ℝ≥0∞) (b : ℝ) :
    Measurable (fun h : Height => cellMean l (smoothedHeight b h)) := by
  unfold cellMean
  let V := (volume : Measure Plane).restrict (cell l)
  have hm := (measurable_smooth_readout b).stronglyMeasurable.integral_prod_right' (ν := V)
  exact hm.measurable.const_mul _

private theorem measurable_cond_variance {η : Mollifier} {l : ℝ≥0∞} {d v t : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (ht : 0 ≤ t) {Φ : Height → ℝ} (hΦ : Measurable Φ) :
    Measurable (condVariance η d v P ξ t Φ) := by
  let F (p : Height × Ω) := Φ (flow η d v ξ 0 t p.1 p.2)
  have hF : Measurable F := hΦ.comp (StationaryProof.measurable_flow (η := η) hd hv hdl hξ ht)
  let m (h : Height) := ∫ ω, F (h, ω) ∂P
  have hm : Measurable m := (hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have he (h : Height) : condVariance η d v P ξ t Φ h = ∫ ω, (F (h, ω) - m h) ^ 2 ∂P := by
    have hh : Measurable (fun ω => F (h, ω)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact variance_eq_integral hh.aemeasurable
  rw [funext he]
  exact (((hF.sub (hm.comp measurable_fst)).pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := P)).measurable

private theorem variance_dilate {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : NoiseSpace l → Ω → ℝ} {a : ℝ} (ha : 0 < a)
    {ξ' : NoiseSpace (l / ENNReal.ofReal a) → Ω' → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise _ ξ' P')
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {t : ℝ} (ht : 0 ≤ t)
    {Φ : Height → ℝ} (hΦ : Measurable Φ) :
    (∫ h, condVariance η (d / a) v P' ξ' t Φ h ∂μ.map (dilate a)) =
      ∫ h, condVariance η d v P ξ (a ^ 2 * t) (Φ ∘ dilate a) h ∂μ := by
  let l' := l / ENNReal.ofReal a
  let d' := d / a
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hlt' : l' < ⊤ := ENNReal.div_lt_top hlt.ne ha₀
  have hd' : 0 < d' := div_pos hd ha
  have hdl' : ENNReal.ofReal d' ≤ l' := by
    change ENNReal.ofReal (d / a) ≤ l / ENNReal.ofReal a
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  have ht₀ : 0 ≤ a ^ 2 * t := mul_nonneg (sq_nonneg _) ht
  have ⟨hmS, hmap⟩ := (spaceTimeMaps l hl).2.2 a ha
  let ζ : NoiseSpace l' → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  have hζ : IsRegularWhiteNoise l' ζ P :=
    (mapNoise_isWhiteNoise l l' _ _ hmS (pow_ne_zero _ (inv_ne_zero ha.ne')) hmap
      Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have htr := (flowTransform η d v l hd hv hdl hlt Ω P ξ hξ 0 (a ^ 2 * t) ht₀).2.2 a ha
  have hscale : a ^ 2 * t / a ^ 2 = t := by field_simp [ha.ne']
  rw [zero_div, hscale] at htr
  have hcond := measurable_cond_variance (η := η) hd' hv hdl' hξ' ht hΦ
  rw [integral_map (measurable_dilate a).aemeasurable hcond.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hμ.2.1] with h hh
  let h' := dilate a h
  have hper : IsPeriodic l' h' := period_dilate ha hh.1
  let U' := flow η d' v ξ' 0 t h'
  let Uζ := flow η d' v ζ 0 t h'
  have hU' : Measurable U' :=
    StationaryProof.measurable_random_flow (η := η) hd' hv hdl' hξ' ht measurable_const
  have hUζ : Measurable Uζ :=
    StationaryProof.measurable_random_flow (η := η) hd' hv hdl' hζ ht measurable_const
  have hnoise : P'.map U' = P.map Uζ :=
    fixed_flow_law (η := η) hd' hv hdl' hlt' hξ' hζ ht hper
  change Var[Φ ∘ U'; P'] = Var[(Φ ∘ dilate a) ∘ flow η d v ξ 0 (a ^ 2 * t) h; P]
  rw [← variance_map hΦ.aemeasurable hU'.aemeasurable, hnoise,
    variance_map hΦ.aemeasurable hUζ.aemeasurable]
  apply variance_congr
  filter_upwards [htr] with ω hω
  exact congrArg Φ (hω h hh.1)

private theorem time_covariance_integrability {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {T : ℝ} (hT : 0 < T) :
    let κ := fun t z => stationaryMeanCovariance η d v μ P ξ (T * t) T 0 z
    Measurable (Function.uncurry κ) ∧ Integrable (fun t => κ t 0) observationTimeLaw ∧
      Integrable (Function.uncurry κ) (observationTimeLaw.prod (volume.restrict (cell l))) := by
  obtain ⟨hprob, hsupp, _, _, _⟩ := observationTimeLawFacts
  let : IsProbabilityMeasure observationTimeLaw := hprob
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let V := (volume : Measure Plane).restrict (cell l)
  let : IsFiniteMeasure V := ⟨by
    change volume.restrict (cell l) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top⟩
  let κ := fun t z => stationaryMeanCovariance η d v μ P ξ (T * t) T 0 z
  have hj : Measurable (fun p : ℝ × Plane => (T * p.1, (0 : Plane), p.2)) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hK := measurable_stationary_covariance (η := η) hd hv hdl hξ μ T
  have hm' := hK.comp hj
  have hm : Measurable (Function.uncurry κ) := hm'
  obtain ⟨B, _, hB⟩ := stationary_covariance_bound (η := η) hd hv hdl hlt hξ T hμ
  have hκ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Plane) : |κ t z| ≤ B := by
    have hu : T * t ≤ T := (mul_le_mul_of_nonneg_left ht.2 hT.le).trans_eq (mul_one T)
    exact hB (T * t) ⟨mul_nonneg hT.le ht.1, hu⟩ T hT 0 z
  have ha : ∀ᵐ t ∂observationTimeLaw, t ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hsupp
  let j₀ (t : ℝ) : ℝ × Plane := (t, 0)
  have hj₀ : Measurable j₀ := measurable_id.prodMk measurable_const
  have hm₀ := hm.comp hj₀
  have hi₀ : Integrable (fun t => κ t 0) observationTimeLaw := by
    change Integrable (Function.uncurry κ ∘ j₀) observationTimeLaw
    refine Integrable.of_bound hm₀.aestronglyMeasurable B ?_
    exact ha.mono fun t ht => by rw [Real.norm_eq_abs]; exact hκ t ht 0
  have hae : ∀ᵐ p : ℝ × Plane ∂observationTimeLaw.prod V, p.1 ∈ Icc (0 : ℝ) 1 := by
    have hs : MeasurableSet {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) 1} :=
      measurable_fst isClosed_Icc.measurableSet
    exact (Measure.ae_prod_iff_ae_ae hs).2 (ha.mono fun _ ht => ae_of_all _ fun _ => ht)
  have hip : Integrable (Function.uncurry κ) (observationTimeLaw.prod V) := by
    refine Integrable.of_bound hm.aestronglyMeasurable B ?_
    exact hae.mono fun p hp => by
      change ‖κ p.1 p.2‖ ≤ B
      rw [Real.norm_eq_abs]
      exact hκ p.1 hp p.2
  exact ⟨hm, hi₀, hip⟩

end MeasurementReduction

open MeasurementReduction in
public theorem strongMeasurementsInUnits : StrongMeasurementsInUnits.Stmt := by
  intro η l l' hlt Ω _ P _ ξ hξ Ω' _ P' _ ξ' hξ' d v hd hv hdl μ hμ T hT₁ hside
  subst l'
  dsimp only
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  let a := Real.sqrt T
  have ha : 0 < a := Real.sqrt_pos.mpr hT
  have haT : a ^ 2 = T := Real.sq_sqrt hT.le
  let l' := l / ENNReal.ofReal a
  let d' := d / a
  let μ' := μ.map (dilate a)
  let κ := fun t z => stationaryMeanCovariance η d v μ P ξ (T * t) T 0 z
  have hstat : IsStationaryLaw η d' v l' μ' :=
    stationaryUnits η d v l hd hv hdl hlt μ hμ a ha
  obtain ⟨hMom, hN⟩ := spread_integrability hd hv hdl hlt hμ hT
  obtain ⟨hκm, hκ₀, hκprod⟩ := time_covariance_integrability hd hv hdl hlt hξ hμ hT
  have hspread := spread_dilate (μ := μ) ha haT
  have hObs : ∀ᵐ t ∂observationTimeLaw, t ∈ Icc (0 : ℝ) 1 :=
    ae_iff.mpr observationTimeLawFacts.2.1
  let Φ₀ (h : Height) := smoothedHeight 1 h 0
  let Ψ₀ (h : Height) := smoothedHeight T h 0
  have hΦ₀ : Measurable Φ₀ := maximiserMeasurable.1.comp
    (show Measurable (fun h : Height => ((1, h), (0 : Plane))) from
      (measurable_const.prodMk measurable_id).prodMk measurable_const)
  have he₀ : Φ₀ ∘ dilate a = Ψ₀ := by
    funext h
    change smoothedHeight 1 (dilate a h) 0 = smoothedHeight T h 0
    rw [smoothed_dilate ha, haT, smul_zero]
  have hpoint (t : ℝ) (ht : 0 ≤ t) :
      (∫ h, condVariance η d' v P' ξ' t Φ₀ h ∂μ') = κ t 0 := by
    rw [variance_dilate ha hd hv hdl hlt hξ hξ' hμ ht hΦ₀, he₀, haT]
    apply integral_congr_ae
    refine ae_of_all _ fun h => ?_
    have ht' : 0 ≤ T * t := mul_nonneg hT.le ht
    have hm := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ ht'
      (measurable_const (a := h))
    have hΨ₀ : Measurable Ψ₀ := maximiserMeasurable.1.comp
      (show Measurable (fun h : Height => ((T, h), (0 : Plane))) from
        (measurable_const.prodMk measurable_id).prodMk measurable_const)
    exact (covariance_self (hΨ₀.comp hm).aemeasurable).symm
  let Φ (h : Height) := cellMean l' (smoothedHeight 1 h)
  let Ψ (h : Height) := cellMean l (smoothedHeight T h)
  have hΦ : Measurable Φ := measurable_cell_readout l' 1
  have he : Φ ∘ dilate a = Ψ := by
    funext h
    change cellMean l' (smoothedHeight 1 (dilate a h)) = cellMean l (smoothedHeight T h)
    have hfun : smoothedHeight 1 (dilate a h) = fun x => smoothedHeight T h (a • x) := by
      funext x
      rw [smoothed_dilate ha, haT]
    rw [hfun]
    exact KPZ.cellMean_dilate hlt ha (smoothedHeight T h)
  have hcell (t : ℝ) (ht : 0 ≤ t) :
      (∫ h, condVariance η d' v P' ξ' t Φ h ∂μ') =
        (l.toReal ^ 2)⁻¹ * ∫ z in cell l, κ t z := by
    rw [variance_dilate ha hd hv hdl hlt hξ hξ' hμ ht hΦ, he, haT]
    exact (stationaryMeanCellVariance η l hlt Ω P ξ hξ d v hd hv hdl μ hμ
      (T * t) T (mul_nonneg hT.le ht) hT).2.2.2
  refine ⟨hstat, hMom, hN, hκm, hκ₀, hκprod, hspread, ?_, ?_⟩
  · change (pointVarianceNormalization η d' l')⁻¹ *
        (∫ t, ∫ h, condVariance η d' v P' ξ' t Φ₀ h ∂μ' ∂observationTimeLaw) = _
    rw [integral_congr_ae (hObs.mono fun t ht => hpoint t ht.1)]
  · change l'.toReal ^ 2 / meanObservationTime *
        (∫ t, ∫ h, condVariance η d' v P' ξ' t Φ h ∂μ' ∂observationTimeLaw) = _
    rw [integral_congr_ae (hObs.mono fun t ht => hcell t ht.1), integral_const_mul]
    have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    have hl₀ : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
    have hc : 0 < meanObservationTime := observationTimeLawFacts.2.2.2.2
    have hL : l'.toReal ^ 2 = l.toReal ^ 2 / T := by
      change (l / ENNReal.ofReal a).toReal ^ 2 = _
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, div_pow, haT]
    rw [hL]
    field_simp [hl₀.ne', hT.ne', hc.ne']
    rfl

end KPZ.Foundations
