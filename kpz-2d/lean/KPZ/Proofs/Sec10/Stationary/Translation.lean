module

public import KPZ.Proofs.Sec10.Stationary.Observables
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-! Spatial transport of the two stationary observables in Proposition 10.4.
For the time increment the same translation is applied to both heights in
their joint law. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.StationaryProof

open Foundations

public theorem weightedOsc_translate {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {μ : Measure Height} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) {r : ℝ} (hr : 0 < r)
    (y : Plane) (p : ℝ≥0∞) :
    eLpNorm (weightedOsc r y) p μ = eLpNorm (weightedOsc r 0) p μ := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := aemeasurable_weightedOsc measurable_id hl hlt (hμ.2.1.mono fun _ h => h.1) hr 0
  change AEMeasurable (weightedOsc r 0) μ at hm
  have hp : MeasurePreserving (Energy.translateHeight y) μ μ :=
    ⟨Energy.measurable_translateHeight y,
      Energy.map_translateHeight stationaryInvariance hd hv hdl hlt hμ y⟩
  rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp]
  apply congrArg (fun f : Height → ℝ≥0∞ => eLpNorm f p μ)
  ext h
  simp only [Function.comp_apply, weightedOsc, heightSup, id_eq, stationary_smooth_translate, add_zero]
  refine le_antisymm (iSup_le fun z => ?_) (iSup_le fun z => ?_)
  · refine (le_iSup (fun x : Plane => ENNReal.ofReal
      (|smoothedHeight 1 h (y + x) - smoothedHeight 1 h y| / heightWeight r 0 x)) (z - y)).trans' ?_
    rw [add_sub_cancel]
    simp only [heightWeight, sub_zero, le_refl]
  · refine (le_iSup (fun x : Plane => ENNReal.ofReal
      (|smoothedHeight 1 h x - smoothedHeight 1 h y| / heightWeight r y x)) (y + z)).trans' ?_
    simp only [heightWeight, add_sub_cancel_left, sub_zero, le_refl]

/-- Joint-law comparison between an arbitrary centre and the origin, the
latter with the stationary start translated by the given centre. -/
public theorem stationary_future_translate {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {H : Ω → Height} (hH : Measurable H)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    {t : ℝ} (ht : 0 ≤ t) (b c : ℝ) (y : Plane) (p : ℝ≥0∞) :
    eLpNorm (fun ω => smoothedHeight b (flow η d v ξ 0 t (H ω) ω) y -
      smoothedHeight 1 (H ω) y - c) p P =
    eLpNorm (fun ω => smoothedHeight b (flow η d v ξ 0 t (Energy.translateHeight y (H ω)) ω) 0 -
      smoothedHeight 1 (Energy.translateHeight y (H ω)) 0 - c) p P := by
  let e := AffineIsometryEquiv.constVAdd ℝ Plane y
  have he (x z : Plane) : x - z ∈ lattice l ↔ e x - e z ∈ lattice l := by
    change x - z ∈ lattice l ↔ (y + x) - (y + z) ∈ lattice l
    rw [add_sub_add_left_eq_sub]
  let S : ℝ × Plane → ℝ × Plane := fun q => (q.1, torusRep l (e q.2))
  obtain ⟨hS, hsmap, _⟩ := torusIsometry η d v l hd hv hdl hlt e he
  let ζ := mapNoise (l' := l) S 1 ξ
  have hmap' : (spaceTimeMeasure l).map S =
      ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure l := by simpa using hsmap
  obtain ⟨_, hzreg, hzsig⟩ := mapNoise_isWhiteNoise l l S 1 hS one_ne_zero hmap'
    Ω P ξ hξ.toIsWhiteNoise
  have hζ := hzreg hξ
  have hpre : S ⁻¹' (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) = Ici 0 ×ˢ univ := by
    ext q
    simp [S]
  have hi := hzsig (Ici 0 ×ˢ (univ : Set Plane))
  rw [hpre] at hi
  have hindζ := indep_of_indep_of_le_right hind hi
  let V (ζ' : NoiseSpace l → Ω → ℝ) (ω : Ω) : Height :=
    flow η d v ζ' 0 t (H ω) ω
  let Q (ζ' : NoiseSpace l → Ω → ℝ) (ω : Ω) : Height × (Fin 1 → Height) :=
    (H ω, fun _ => V ζ' ω)
  have hlaw : P.map (Q ξ) = P.map (Q ζ) := by
    simpa only [zero_add, Q, V] using flowLaw η d v l hd hv hdl hlt Ω P ξ hξ Ω P ζ hζ
      0 0 H H hH hH rfl hper hind hindζ 1 (fun _ => t) (fun _ => ht)
  have hQm (ζ' : NoiseSpace l → Ω → ℝ) (hζ' : IsRegularWhiteNoise l ζ' P) :
      Measurable (Q ζ') := hH.prodMk (Measurable.of_eval fun _ =>
    StationaryProof.measurable_random_flow (η := η) hd hv hdl hζ' ht hH)
  have hsmooth (s : ℝ) : Measurable (fun h : Height => smoothedHeight s h y) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  let J (q : Height × (Fin 1 → Height)) :=
    smoothedHeight b (q.2 0) y - smoothedHeight 1 q.1 y - c
  have hJ : Measurable J :=
    (((hsmooth b).comp ((measurable_pi_apply 0).comp measurable_snd)).sub
      ((hsmooth 1).comp measurable_fst)).sub_const _
  have hnorm : eLpNorm (J ∘ Q ξ) p P = eLpNorm (J ∘ Q ζ) p P := by
    rw [← eLpNorm_map_measure hJ.aestronglyMeasurable (hQm ξ hξ).aemeasurable,
      ← eLpNorm_map_measure hJ.aestronglyMeasurable (hQm ζ hζ).aemeasurable, hlaw]
  refine hnorm.trans (eLpNorm_congr_ae ?_)
  have htr := (flowTransform η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.1 e he
  filter_upwards [htr, hper] with ω hω hpω
  have hh : Energy.translateHeight y (V ζ ω) =
      flow η d v ξ 0 t (Energy.translateHeight y (H ω)) ω := hω _ hpω
  change smoothedHeight b (V ζ ω) y - smoothedHeight 1 (H ω) y - c =
    smoothedHeight b (flow η d v ξ 0 t (Energy.translateHeight y (H ω)) ω) 0 -
      smoothedHeight 1 (Energy.translateHeight y (H ω)) 0 - c
  rw [← hh, stationary_smooth_translate, stationary_smooth_translate, add_zero]

end KPZ.StationaryProof
