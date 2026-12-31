module

import KPZ.Proofs.Common.ObservationTime
import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Sec07.Ordered.FlowLaws
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import KPZ.Proofs.Foundations.LinearField.SmoothSeries
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec05.Value.Stationary

/-! The stationary two-time law and the ordered energy pairing of
Step 1 of the proof of Lemma 7.4. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Skew

open Foundations Foundations.StationaryProof OrderedProof

public theorem scaledObservation_mean (τ : ℝ) :
    (∫ t, t ∂scaledObservationTimeLaw τ) = τ * meanObservationTime := by
  rw [scaledObservationTimeLaw, integral_map (by fun_prop : Measurable (fun t : ℝ => τ * t)).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t) _), integral_const_mul, meanObservationTime]

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {H : ℝ → Ω → Height}

private theorem stationary_pair_law (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (hH : IsStationarySolution η d v ξ P H) {t : ℝ} (ht : 0 ≤ t) :
    P.map (fun ω => (H 0 ω, H t ω)) =
      (μ.prod P).map (fun z : Height × Ω => (z.1, flow η d v ξ 0 t z.1 z.2)) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hlaw : P.map (fun ω => center l (H 0 ω)) = μ := by
    obtain ⟨ν, _, hu⟩ := stationaryLaw η d v l hd hv hdl hlt
    exact (hu _ (hH.law 0)).trans (hu _ hμ).symm
  have hcen : (fun ω => center l (H 0 ω)) =ᵐ[P] H 0 :=
    hH.normalised.mono fun _ h => ValueProof.center_eq h
  have hmap : P.map (H 0) = μ := (Measure.map_congr hcen.symm).trans hlaw
  have hper : ∀ᵐ ω ∂P, IsPeriodic l (H 0 ω) :=
    (start_support hl hlt hμ (hH.measurable 0) hmap).mono fun _ h => h.1
  have hpast : ∃ φ : Ω → Height, Measurable[noiseSigma ξ (Iic 0 ×ˢ univ)] φ ∧
      H 0 =ᵐ[P] φ := by
    obtain ⟨φ, hφ, hEq⟩ := hH.past 0
    exact ⟨φ, hφ, hcen.symm.trans hEq⟩
  have hind := Pullback.past_indep hξ hpast
  have hfst : (μ.prod P).map (Prod.fst : Height × Ω → Height) = μ :=
    measurePreserving_fst.map_eq
  have he := ordered_flow_law_at (η := η) hd hv hdl hlt hξ (product_noise hξ μ)
    (s := 0) (s' := 0) ht (hH.measurable 0) measurable_fst (hmap.trans hfst.symm) hper
    hind (product_indep hξ μ (Ici 0 ×ˢ univ))
  rw [zero_add] at he
  refine (Measure.map_congr ?_).trans he
  rcases ht.eq_or_lt with rfl | ht'
  · exact Filter.Eventually.of_forall fun ω => congrArg (Prod.mk (H 0 ω))
      (FlowProof.flow_diagonal (η := η) (d := d) (v := v) ξ 0 (H 0 ω) ω).symm
  · exact (hH.flow 0 t ht').mono fun _ hw => congrArg (fun z => (_, z)) hw

/-- A measurable representative of a normalised test, agreeing with the
test on periodic input heights. -/
@[expose] public noncomputable def testQuotient (l : ℝ≥0∞) (h : Plane → ℝ) (H : Height) : ℝ :=
  (∫ x in cell l, h x * Real.exp (center l H x)) /
    (∫ x in cell l, periodize l (heatKernel 1) x * Real.exp (center l H x))

public theorem testQuotient_eq {h : Plane → ℝ} (hl : 0 < l) (hlt : l < ⊤)
    (hh : Continuous h) (hp : IsPeriodic l h) {z : Height} (hz : IsPeriodic l z) :
    testQuotient l h z = normalizedHeightTest l h z :=
  (NormalizedTest.test_center_quotient hl hlt hh hp hz).symm

public theorem testQuotient_measurable {h : Plane → ℝ} (hl : 0 < l) (hlt : l < ⊤)
    (hh : Continuous h) : Measurable (testQuotient l h) := by
  let ν := (volume : Measure Plane).restrict (cell l)
  have hc : Measurable (fun z : Height × Plane => Real.exp (center l z.1 z.2)) :=
    Real.continuous_exp.measurable.comp (continuous_eval.measurable.comp
      (((measurable_center hl hlt).comp measurable_fst).prodMk measurable_snd))
  have hw := (freeHeat_periodized_spatial (ENNReal.toReal_pos hl.ne' hlt.ne).ne' one_pos).1.continuous
  exact (((hh.measurable.comp measurable_snd).mul hc).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable.div
    (((hw.measurable.comp measurable_snd).mul hc).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable

public theorem testQuotient_bound {h : Plane → ℝ} (hl : 0 < l) (hlt : l < ⊤)
    (hh : Continuous h) (hp : IsPeriodic l h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |testQuotient l h z| ≤ B := by
  let w := periodize l (heatKernel 1)
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hw : Continuous w := (freeHeat_periodized_spatial ha one_pos).1.continuous
  have hw₀ (x : Plane) : 0 < w x := freeHeat_periodized_pos ha one_pos x
  have hwp : IsPeriodic l w := fun a ha x => WeightAux.periodize_add_lattice l _ x ha
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt
    (h := ⟨fun x => h x / w x, hh.div hw (fun x => (hw₀ x).ne')⟩)
    (by intro a ha x; change h (x+a) / w (x+a) = h x / w x; rw [hp a ha, hwp a ha])
  let B := max C 0
  refine ⟨B, le_max_right _ _, fun z => ?_⟩
  let e (x : Plane) := Real.exp (center l z x)
  let ν := (volume : Measure Plane).restrict (cell l)
  have he : Continuous e := Real.continuous_exp.comp (center l z).continuous
  have hI : Integrable (fun x => w x * e x) ν :=
    LinearField.integrable_cell_continuous hl hlt (hw.mul he)
  have hD : 0 ≤ ∫ x, w x * e x ∂ν :=
    integral_nonneg (fun x => mul_nonneg (hw₀ x).le (Real.exp_pos _).le)
  have hb (x : Plane) : |h x| ≤ B * w x := by
    have hbound := (hC x).trans (le_max_left C 0)
    change |h x / w x| ≤ B at hbound
    rwa [abs_div, abs_of_pos (hw₀ x), div_le_iff₀ (hw₀ x)] at hbound
  change |(∫ x, h x * e x ∂ν) / (∫ x, w x * e x ∂ν)| ≤ B
  rcases hD.eq_or_lt with hD | hD
  · rw [← hD, div_zero, abs_zero]
    exact le_max_right _ _
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (f := fun x => h x * e x) (hI.const_mul B) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (Real.exp_pos _).le

omit [IsProbabilityMeasure P] in
private theorem stationary_height_periodic (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hH : IsStationarySolution η d v ξ P H) (t : ℝ) :
    ∀ᵐ ω ∂P, IsPeriodic l (H t ω) :=
  flow_periodic_of_center_law ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hlt
    (hH.law t) (hH.measurable t) rfl

/-- The ordered energy from a stationary solution uses its two-time law.
A bounded measurable representative on the periodic support suffices. -/
private theorem energyPairing_stationary (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (hH : IsStationarySolution η d v ξ P H) {τ : ℝ} (hτ : 0 ≤ τ)
    {V W V' W' : Height → ℝ}
    (hm : Measurable V') (hm' : Measurable W')
    (hc : ∀ h : Height, IsPeriodic l h → V' h = V h ∧ W' h = W h)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ h, |V' h| ≤ B ∧ |W' h| ≤ B) :
    let E := fun t => ∫ ω, W (H 0 ω) * (V (H 0 ω) - V (H t ω)) ∂P
    Integrable E (scaledObservationTimeLaw τ) ∧
      energyPairing η d v τ μ P ξ V W = 2 * ∫ t, E t ∂scaledObservationTimeLaw τ := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure (scaledObservationTimeLaw τ) :=
    KPZ.scaledObservationTimeLaw_probability τ
  let G := fun z : Height × Height => W' z.1 * (V' z.1 - V' z.2)
  have hG : Measurable G := (hm'.comp measurable_fst).mul
    ((hm.comp measurable_fst).sub (hm.comp measurable_snd))
  have hGb (z : Height × Height) : |G z| ≤ B * (B+B) := by
    unfold G
    rw [abs_mul]
    exact mul_le_mul (hb _).2
      ((abs_sub _ _).trans (add_le_add (hb _).1 (hb _).1)) (abs_nonneg _) hB
  let F (t : ℝ) (z : Height × Ω) := (z.1, flow η d v ξ 0 t z.1 z.2)
  have hFm : Measurable (fun z : ℝ × (Height × Ω) => F (max z.1 0) z.2) :=
    measurable_snd.fst.prodMk ((flowWeak_measurable_clamped_flow η hd hv hdl
      hξ.measurable_uncurry 0).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  let J := fun t => ∫ z, G (F (max t 0) z) ∂μ.prod P
  have hJm : Measurable J := (hG.comp hFm).stronglyMeasurable.integral_prod_right'.measurable
  have hJb (t : ℝ) : |J t| ≤ B * (B+B) := by
    have hh := norm_integral_le_of_norm_le_const (μ := μ.prod P)
      (f := fun z => G (F (max t 0) z)) (Filter.Eventually.of_forall (fun z => hGb (F (max t 0) z)))
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, J] using hh
  have hJ := Trial.integrable_bounded (μ := scaledObservationTimeLaw τ) hJm hJb
  have hE (t : ℝ) (ht : 0 ≤ t) :
      (∫ ω, W (H 0 ω) * (V (H 0 ω) - V (H t ω)) ∂P) = J t := by
    have hl := stationary_pair_law hd hv hdl hlt hξ hμ hH ht
    have hF : Measurable (F t) := by
      have hh := hFm.comp (show Measurable (fun z : Height × Ω => (t,z)) from measurable_const.prodMk measurable_id)
      simpa only [Function.comp_def, max_eq_left ht] using hh
    calc
      _ = ∫ ω, G (H 0 ω, H t ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [stationary_height_periodic hd hdl hlt hH 0,
          stationary_height_periodic hd hdl hlt hH t] with ω h0 ht'
        simp only [G, (hc _ h0).1, (hc _ h0).2, (hc _ ht').1]
      _ = J t := by
        rw [← integral_map ((hH.measurable 0).prodMk (hH.measurable t)).aemeasurable
          hG.aestronglyMeasurable, hl, integral_map hF.aemeasurable hG.aestronglyMeasurable]
        simp only [J, max_eq_left ht, F]
  have hEae : (fun t => ∫ ω, W (H 0 ω) * (V (H 0 ω) - V (H t ω)) ∂P) =ᵐ[scaledObservationTimeLaw τ] J :=
    (KPZ.scaledObservationTimeLaw_ae_mem hτ).mono fun t ht => hE t ht.1
  refine ⟨hJ.congr hEae.symm, ?_⟩
  rw [energyPairing, integral_congr_ae hEae]
  congr 1
  apply integral_congr_ae
  filter_upwards [KPZ.scaledObservationTimeLaw_ae_mem hτ] with t ht
  have hF : Measurable (F t) := by
    have hh := hFm.comp (show Measurable (fun z : Height × Ω => (t,z)) from measurable_const.prodMk measurable_id)
    simpa only [Function.comp_def, max_eq_left ht.1] using hh
  have hGF : Integrable (fun z => G (F t z)) (μ.prod P) :=
    Trial.integrable_bounded (hG.comp hF) fun _ => hGb _
  have hper := rightHeight_periodic hd hv hdl hlt hξ hμ ht.1
  have heq : (fun z : Height × Ω => W z.1 * (V z.1 - V (flow η d v ξ 0 t z.1 z.2))) =ᵐ[μ.prod P]
      (fun z => G (F t z)) := by
    filter_upwards [ordered_periodic_start (P := P) hμ, hper] with z h0 ht'
    simp only [G, F, rightHeight] at ht' ⊢
    rw [(hc _ h0.1).1, (hc _ h0.1).2, (hc _ ht').1]
  change (∫ h, ∫ ω, W h * (V h - V (flow η d v ξ 0 t h ω)) ∂P ∂μ) = J t
  calc
    _ = ∫ z : Height × Ω, W z.1 * (V z.1 - V (flow η d v ξ 0 t z.1 z.2)) ∂μ.prod P :=
      integral_integral (f := fun h ω => W h * (V h - V (flow η d v ξ 0 t h ω))) (hGF.congr heq.symm)
    _ = ∫ z, G (F t z) ∂μ.prod P := integral_congr_ae heq
    _ = _ := by simp only [J, max_eq_left ht.1]

/-- The skew difference of two energy entries is the expectation in the
two orders of observation, as in Step 1 of the proof of Lemma 7.4. -/
public theorem energy_skew_stationary (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (hH : IsStationarySolution η d v ξ P H) {τ : ℝ} (hτ : 0 ≤ τ)
    {V W V' W' : Height → ℝ}
    (hm : Measurable V') (hm' : Measurable W')
    (hc : ∀ h : Height, IsPeriodic l h → V' h = V h ∧ W' h = W h)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ h, |V' h| ≤ B ∧ |W' h| ≤ B) :
    let S := fun t => ∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P
    Integrable S (scaledObservationTimeLaw τ) ∧
      (energyPairing η d v τ μ P ξ V W - energyPairing η d v τ μ P ξ W V) / 2 =
        ∫ t, S t ∂scaledObservationTimeLaw τ := by
  obtain ⟨hI, he⟩ := energyPairing_stationary hd hv hdl hlt hξ hμ hH hτ hm hm' hc hB hb
  obtain ⟨hI', he'⟩ := energyPairing_stationary hd hv hdl hlt hξ hμ hH hτ hm' hm
    (fun z hz => (hc z hz).symm) hB (fun z => (hb z).symm)
  have hprod (s t : ℝ) : Integrable (fun ω => V (H s ω) * W (H t ω)) P := by
    refine (Trial.integrable_bounded (μ := P) ((hm.comp (hH.measurable s)).mul
      (hm'.comp (hH.measurable t))) (B := B^2) ?_).congr ?_
    · intro ω
      change |V' (H s ω) * W' (H t ω)| ≤ _
      rw [abs_mul, pow_two]
      exact mul_le_mul (hb _).1 (hb _).2 (abs_nonneg _) hB
    · filter_upwards [stationary_height_periodic hd hdl hlt hH s,
        stationary_height_periodic hd hdl hlt hH t] with ω hs ht
      change V' (H s ω) * W' (H t ω) = _
      rw [(hc _ hs).1, (hc _ ht).2]
  let E := fun t => ∫ ω, W (H 0 ω) * (V (H 0 ω) - V (H t ω)) ∂P
  let E' := fun t => ∫ ω, V (H 0 ω) * (W (H 0 ω) - W (H t ω)) ∂P
  have hh (t : ℝ) : E t - E' t =
      ∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P := by
    unfold E E'
    simp_rw [mul_sub, mul_comm (W (H 0 _))]
    rw [integral_sub (hprod 0 0) (hprod t 0), integral_sub (hprod 0 0) (hprod 0 t),
      integral_sub (hprod 0 t) (hprod t 0)]
    ring
  refine ⟨(hI.sub hI').congr (Filter.Eventually.of_forall hh), ?_⟩
  dsimp only
  rw [he, he']
  have hie : (∫ t, E t ∂scaledObservationTimeLaw τ) -
      (∫ t, E' t ∂scaledObservationTimeLaw τ) =
      ∫ t, ∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P
        ∂scaledObservationTimeLaw τ := by
    rw [← integral_sub hI hI']
    exact integral_congr_ae (Filter.Eventually.of_forall hh)
  linarith only [hie]

end KPZ.Skew
