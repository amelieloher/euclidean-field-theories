module

public import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Transporting a stationary height law

Compare the law on a product space with the law from an arbitrary independent
start, using the fixed-time flow law.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.StationaryProof

theorem image_start_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height} [IsProbabilityMeasure μ]
    {F : Height → Height} (hF : Measurable F) (s : ℝ) :
    Indep (MeasurableSpace.comap (F ∘ (Prod.fst : Height × Ω → Height)) inferInstance)
      (noiseSigma (fun f (q : Height × Ω) => ξ f q.2) (Ici s ×ˢ univ)) (μ.prod P) := by
  apply indep_of_indep_of_le_left (product_indep hξ μ (Ici s ×ˢ univ))
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hF.comap_le

theorem stationary_from_start {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hLaw : FlowLaw.Stmt) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {H : Ω → Height} (hH : Measurable H)
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    (hsupp : ∀ᵐ ω ∂P, IsPeriodic l (H ω) ∧ cellMean l (H ω) = 0)
    (hstation : ∀ t : ℝ, 0 < t →
      P.map (fun ω => center l (flow η d v ξ 0 t (H ω) ω)) = P.map H) :
    IsStationaryLaw η d v l (P.map H) := by
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  have hb := heightBasics l hl hlt
  refine ⟨⟨by rw [Measure.map_apply hH MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_, ?_⟩
  · exact (ae_map_iff (p := fun h : Height => IsPeriodic l h ∧ cellMean l h = 0)
      hH.aemeasurable (hb.2.2.2.1.inter (hb.1.measurable (measurableSet_singleton 0)))).2 hsupp
  · intro Ω' _ P' _ ξ' hξ' H' hH' hmap hind' t ht
    have h := centered_flow_law (η := η) hLaw hd hv hdl hlt hξ' hξ ht.le hH' hH hmap
      (((ae_map_iff (p := fun h : Height => IsPeriodic l h) hH'.aemeasurable hb.2.2.2.1).1
        (by rw [hmap]; exact (ae_map_iff (p := fun h : Height => IsPeriodic l h)
          hH.aemeasurable hb.2.2.2.1).2 (hsupp.mono fun _ h => h.1)))) hind' hind
    rw [zero_add] at h
    exact h.trans (hstation t ht)

theorem flow_periodic_of_center_law {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Height} {μ : Measure Height}
    (hl : 0 < l) (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) (hU : Measurable U)
    (hmap : P.map (center l ∘ U) = μ) :
    ∀ᵐ ω ∂P, IsPeriodic l (U ω) := by
  filter_upwards [start_support hl hlt hμ ((measurable_center hl hlt).comp hU) hmap] with ω hω
  intro b hb x
  have h := hω.1 b hb x
  change U ω (x + b) - cellMean l (U ω) = U ω x - cellMean l (U ω) at h
  exact sub_left_inj.mp h

end KPZ.Foundations.StationaryProof
