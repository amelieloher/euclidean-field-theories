module

import KPZ.Proofs.Common.ObservationTime
public import KPZ.Defs.MatrixMeasurements
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Sec07.Measurements.Rate
import KPZ.Proofs.Foundations.MeasurementIntegrals
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction

/-! Transfer the diagonal measurements to the stationary solution as used in
Step 1 of the proof of Proposition 7.5. The energy transfer uses the joint law of both endpoints. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.Measurements
open Foundations

private theorem center_initial {η : Mollifier} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}
    (hH : IsStationarySolution η d v ξ P H) :
    (fun ω => center l (H 0 ω)) =ᵐ[P] H 0 := by
  filter_upwards [hH.normalised] with ω hω
  ext x
  change H 0 ω x - cellMean l (H 0 ω) = H 0 ω x
  rw [hω, sub_zero]

private theorem endpoint_expectation {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height} {μ : Measure Height}
    (hH : IsStationarySolution η d v ξ P H) (hμ : IsStationaryLaw η d v l μ)
    (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hmap : P.map (H 0) = μ) {t : ℝ} (ht : 0 ≤ t)
    {G : Height × Height → ℝ} (hG : Measurable G) :
    (∫ z, G (z.1, flow η d v ξ 0 t z.1 z.2) ∂μ.prod P) =
      ∫ ω, G (H 0 ω, H t ω) ∂P := by
  let : IsProbabilityMeasure μ := hμ.1
  let ξ' : NoiseSpace l → Height × Ω → ℝ := fun f z => ξ f z.2
  have hξ' : IsRegularWhiteNoise l ξ' (μ.prod P) := StationaryProof.product_noise hξ μ
  have hper := StationaryProof.start_support ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hlt
    hμ (hH.measurable 0) hmap
  obtain ⟨φ, hm, he⟩ := hH.past 0
  have hInd := Pullback.past_indep hξ (show ∃ φ, Measurable[noiseSigma ξ (Iic 0 ×ˢ univ)] φ ∧
    H 0 =ᵐ[P] φ from ⟨φ, hm, (center_initial hH).symm.trans he⟩)
  have hLaw := flowLaw η d v l hd hv hdl hlt Ω P ξ hξ (Height × Ω) (μ.prod P) ξ' hξ'
    0 0 (H 0) Prod.fst (hH.measurable 0) measurable_fst
    (hmap.trans measurePreserving_fst.map_eq.symm) (hper.mono fun _ h => h.1)
    hInd (StationaryProof.product_indep hξ μ _) 1 (fun _ => t) (fun _ => ht)
  let J (p : Height × (Fin 1 → Height)) := G (p.1, p.2 0)
  have hJ : Measurable J := hG.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hs : Measurable (fun ω => (H 0 ω, fun _ : Fin 1 => flow η d v ξ 0 (0+t) (H 0 ω) ω)) :=
    (hH.measurable 0).prodMk (measurable_pi_iff.mpr fun _ =>
      StationaryProof.measurable_random_flow hd hv hdl hξ (by simpa using ht) (hH.measurable 0))
  have hs' : Measurable (fun z : Height × Ω =>
      (z.1, fun _ : Fin 1 => flow η d v ξ' 0 (0+t) z.1 z)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun _ =>
      StationaryProof.measurable_random_flow hd hv hdl hξ' (by simpa using ht) measurable_fst)
  have hprod (z : Height × Ω) :
      flow η d v ξ' 0 t z.1 z = flow η d v ξ 0 t z.1 z.2 := by
    unfold flow evolve ξ' transitionKernel weight
    rfl
  have hcarry : ∀ᵐ ω ∂P, H t ω = flow η d v ξ 0 t (H 0 ω) ω := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ae_of_all _ fun ω => (FlowProof.flow_diagonal (η := η) (d := d) (v := v) ξ 0 (H 0 ω) ω).symm
    · exact hH.flow 0 t ht
  calc
    _ = ∫ p, J p ∂(μ.prod P).map (fun z => (z.1, fun _ : Fin 1 => flow η d v ξ' 0 (0+t) z.1 z)) := by
      rw [integral_map hs'.aemeasurable hJ.aestronglyMeasurable]
      simp only [J, zero_add, hprod]
    _ = ∫ p, J p ∂P.map (fun ω => (H 0 ω, fun _ : Fin 1 => flow η d v ξ 0 (0+t) (H 0 ω) ω)) := by
      rw [hLaw]
    _ = _ := by
      rw [integral_map hs.aemeasurable hJ.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hcarry] with ω hω
      simp only [J, zero_add, hω]

public theorem stationary_diagonal {η : Mollifier} {d v τ : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height} {μ : Measure Height}
    (hH : IsStationarySolution η d v ξ P H) (hμ : IsStationaryLaw η d v l μ)
    (hξ : IsRegularWhiteNoise l ξ P) (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hτ : τ ∈ Ioc (0 : ℝ) 1)
    {V : Height → ℝ} (hV : Measurable V) (hb : ∃ K : ℝ, ∀ h : Height, IsPeriodic l h → |V h| ≤ K)
    (hinv : ∀ h : Height, IsPeriodic l h → ∀ c : ℝ, V (h + ContinuousMap.const Plane c) = V h) :
    let F (t : ℝ) (ω : Ω) := V (H t ω)
    variance V μ = variance (F 0) P ∧
      Integrable (fun t => ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P) (scaledObservationTimeLaw τ) ∧
      energyPairing η d v τ μ P ξ V V =
        2 * ∫ t, ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P ∂scaledObservationTimeLaw τ := by
  intro F
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd.2).trans_eq ENNReal.ofReal_one).trans hl
  obtain ⟨m, _, hm⟩ := stationaryLaw η d v l hd.1 hv.le hdl hlt
  have hmap : P.map (H 0) = μ :=
    (Measure.map_congr (center_initial hH).symm).trans ((hm _ (hH.law 0)).trans (hm μ hμ).symm)
  refine ⟨?_, ?_⟩
  · rw [← hmap]
    exact variance_map hV.aemeasurable (hH.measurable 0).aemeasurable
  let G (q : Height × Height) := V q.1 * (V q.1 - V q.2)
  have hG : Measurable G :=
    (hV.comp measurable_fst).mul ((hV.comp measurable_fst).sub (hV.comp measurable_snd))
  let I (z : ℝ × (Height × Ω)) := G (z.2.1, flow η d v ξ 0 z.1 z.2.1 z.2.2)
  let β := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure β := KPZ.scaledObservationTimeLaw_probability τ
  let : IsProbabilityMeasure μ := hμ.1
  have hI : Integrable I (β.prod (μ.prod P)) :=
    ((stationaryMeasurementIntegrals η Ω P l ξ hξ hl hlt d hd v hv μ hμ).2.2 τ hτ
      V V hV hV (by obtain ⟨K,hK⟩ := hb; exact ⟨K, fun h hh => ⟨hK h hh, hK h hh⟩⟩) hinv).1
  have he : (fun t => ∫ z, I (t, z) ∂μ.prod P) =ᵐ[β]
      fun t => ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P := by
    filter_upwards [KPZ.scaledObservationTimeLaw_ae_mem hτ.1.le] with t ht
    exact endpoint_expectation hH hμ hξ hd.1 hv.le hdl hlt hmap ht.1 hG
  refine ⟨hI.integral_prod_left.congr he, ?_⟩
  unfold energyPairing
  congr 1
  rw [← integral_congr_ae he]
  apply integral_congr_ae
  filter_upwards [hI.prod_right_ae] with t ht
  exact (integral_prod (fun z => I (t, z)) ht).symm

end KPZ.Measurements
