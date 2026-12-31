module

import KPZ.Proofs.Common.ObservationTime
import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Defs.Observation.Dynamic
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

public import KPZ.Proofs.Sec07.Skew.StationaryPairing
public import KPZ.Proofs.Sec07.Skew.Readouts
import KPZ.Proofs.Sec07.Skew.TestPairing
import KPZ.Proofs.Sec07.Covariance.TestTransform
import KPZ.Proofs.Sec07.Entries.Numerator

/-!
# The skew entry at a general law as an integral of two-time expectations

Copied from `KPZ/Proofs/Sec07/Skew/StationaryPairing.lean` and `.../Readouts.lean` (original paper, law
β_τ; Step 1 of the proof of Lemma 7.4), with β_τ replaced by a law ν on [0, ∞). The private lemmas
`stationary_pair_law`, `stationary_height_periodic`, `energyPairing_stationary` and
`skew_single_readout` are copied.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Observation.DynamicProof

open Foundations Foundations.StationaryProof OrderedProof Skew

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
    (hH : IsStationarySolution η d v ξ P H) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    {V W V' W' : Height → ℝ}
    (hm : Measurable V') (hm' : Measurable W')
    (hc : ∀ h : Height, IsPeriodic l h → V' h = V h ∧ W' h = W h)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ h, |V' h| ≤ B ∧ |W' h| ≤ B) :
    let E := fun t => ∫ ω, W (H 0 ω) * (V (H 0 ω) - V (H t ω)) ∂P
    Integrable E ν ∧
      energyPairing ν η d v μ P ξ V W = 2 * ∫ t, E t ∂ν := by
  let : IsProbabilityMeasure μ := hμ.1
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
  have hJ := Trial.integrable_bounded (μ := ν) hJm hJb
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
  have hEae : (fun t => ∫ ω, W (H 0 ω) * (V (H 0 ω) - V (H t ω)) ∂P) =ᵐ[ν] J :=
    hν.mono fun t ht => hE t ht
  refine ⟨hJ.congr hEae.symm, ?_⟩
  rw [energyPairing, integral_congr_ae hEae]
  congr 1
  apply integral_congr_ae
  filter_upwards [hν] with t ht
  have hF : Measurable (F t) := by
    have hh := hFm.comp (show Measurable (fun z : Height × Ω => (t,z)) from measurable_const.prodMk measurable_id)
    simpa only [Function.comp_def, max_eq_left ht] using hh
  have hGF : Integrable (fun z => G (F t z)) (μ.prod P) :=
    Trial.integrable_bounded (hG.comp hF) fun _ => hGb _
  have hper := rightHeight_periodic hd hv hdl hlt hξ hμ ht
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
    _ = _ := by simp only [J, max_eq_left ht]

/-- The skew difference of two energy entries is the expectation in the
two orders of observation, as in Step 1 of the proof of Lemma 7.4. -/
public theorem energy_skew_stationary_at (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (hH : IsStationarySolution η d v ξ P H) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    {V W V' W' : Height → ℝ}
    (hm : Measurable V') (hm' : Measurable W')
    (hc : ∀ h : Height, IsPeriodic l h → V' h = V h ∧ W' h = W h)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ h, |V' h| ≤ B ∧ |W' h| ≤ B) :
    let S := fun t => ∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P
    Integrable S ν ∧
      (energyPairing ν η d v μ P ξ V W - energyPairing ν η d v μ P ξ W V) / 2 =
        ∫ t, S t ∂ν := by
  obtain ⟨hI, he⟩ := energyPairing_stationary hd hv hdl hlt hξ hμ hH hν hm hm' hc hB hb
  obtain ⟨hI', he'⟩ := energyPairing_stationary hd hv hdl hlt hξ hμ hH hν hm' hm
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
  have hie : (∫ t, E t ∂ν) -
      (∫ t, E' t ∂ν) =
      ∫ t, ∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P
        ∂ν := by
    rw [← integral_sub hI hI']
    exact integral_congr_ae (Filter.Eventually.of_forall hh)
  linarith only [hie]

private theorem skew_single_readout (η : Mollifier) (ψ : MatrixBump) {d v : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 ≤ v) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {H : ℝ → Ω → Height} (hH : IsStationarySolution η d v ξ P H) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t) (i : Fin 2) :
    let V := fun z => directionalHeightTest η ψ d l i z ^ 2
    let W := radialHeightTest ψ l
    let S := fun t => ∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P
    Integrable S ν ∧
      (energyPairing ν η d v μ P ξ V W - energyPairing ν η d v μ P ξ W V) / 2 =
        ∫ t, S t ∂ν := by
  let f := periodize l (radialTestNumerator ψ)
  let g := periodize l (directionalTestNumerator η ψ d i)
  let V := fun z => directionalHeightTest η ψ d l i z ^ 2
  let W := radialHeightTest ψ l
  let V' := fun z => testQuotient l g z ^ 2
  let W' := testQuotient l f
  have hl₀ := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.2 hd.2).trans hl
  obtain ⟨hf, hfp, _⟩ := radial_test_data ψ hl hlt
  obtain ⟨hg, hgp, _⟩ := directional_test_data η ψ hd hl hlt i
  obtain ⟨A, hA, ha⟩ := testQuotient_bound hl₀ hlt hf.continuous hfp
  obtain ⟨B, hB, hb⟩ := testQuotient_bound hl₀ hlt hg.continuous hgp
  have hVm : Measurable V' := (testQuotient_measurable hl₀ hlt hg.continuous).pow_const 2
  have hWm : Measurable W' := testQuotient_measurable hl₀ hlt hf.continuous
  have he (z : Height) (hz : IsPeriodic l z) : V' z = V z ∧ W' z = W z :=
    ⟨congrArg (fun y : ℝ => y^2) (testQuotient_eq hl₀ hlt hg.continuous hgp hz),
      testQuotient_eq hl₀ hlt hf.continuous hfp hz⟩
  have hbound (z : Height) : |V' z| ≤ max A (B^2) ∧ |W' z| ≤ max A (B^2) := by
    refine ⟨?_, (ha z).trans (le_max_left _ _)⟩
    change |testQuotient l g z ^ 2| ≤ _
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb z) 2).trans (le_max_right _ _)
  exact energy_skew_stationary_at hd.1 hv hdl hlt hξ hμ hH hν hVm hWm he
    (hA.trans (le_max_left A (B^2))) hbound

public theorem skew_readout_at (η : Mollifier) (ψ : MatrixBump) {d v : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 ≤ v) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {H : ℝ → Ω → Height} (hH : IsStationarySolution η d v ξ P H) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t) :
    let V := fun i z => directionalHeightTest η ψ d l i z ^ 2
    let W := radialHeightTest ψ l
    let S := fun t => ∑ i : Fin 2,
      ∫ ω, V i (H 0 ω) * W (H t ω) - V i (H t ω) * W (H 0 ω) ∂P
    Integrable S ν ∧
      directionalSkew ν η ψ d v μ P ξ = ∫ t, S t ∂ν := by
  let V := fun i z => directionalHeightTest η ψ d l i z ^ 2
  let W := radialHeightTest ψ l
  let S := fun (i : Fin 2) (t : ℝ) =>
    ∫ ω, V i (H 0 ω) * W (H t ω) - V i (H t ω) * W (H 0 ω) ∂P
  have h (i : Fin 2) := skew_single_readout η ψ hd hv hl hlt hξ hμ hH hν i
  have hS (i : Fin 2) : Integrable (S i) ν := (h i).1
  refine ⟨integrable_finsetSum _ (fun i _ => hS i), ?_⟩
  dsimp only [directionalSkew]
  rw [integral_finsetSum _ (fun i _ => hS i)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

end KPZ.Observation.DynamicProof
