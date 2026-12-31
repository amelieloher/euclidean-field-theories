module

public import SigmaModel.Statements.Compact.Laws
public import SigmaModel.Proofs.Compact.Laws.Density

/-! # CompactHistoryNormalisation (P2:L1787–1797, L1876)
The history density and both its marginal and joint pushforwards are normalized
and measurable in the endpoint. -/

public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel

theorem CompactHistoryNormalisation.proof : CompactHistoryNormalisation.Stmt := by
  intro r Γ X _ _ _ h D hfin _ hw hu hn hi
  let := hfin
  have hZ : Measurable h.Z :=
    hw.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable (fun p : r × Γ => ENNReal.ofReal (h.weight p.1 p.2 / h.Z p.1)) :=
    (hw.div (hZ.comp measurable_fst)).ennreal_ofReal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hp : 0 < h.Z z := lt_of_lt_of_le zero_lt_one (hi z hz).2
    have hl : IsProbabilityMeasure (h.law z) :=
      probability_withDensity_integral (hi z hz).1
        (Filter.Eventually.of_forall (hn z hz)) hp
    have hundo : Measurable (h.undo z) := hu.comp (measurable_const.prodMk measurable_id)
    have hjoint : Measurable (fun γ : Γ => (z, γ)) := measurable_const.prodMk measurable_id
    refine ⟨hl, ⟨?_⟩, ⟨?_⟩⟩
    · rw [HistoryWeights.reverse, Measure.map_apply hundo MeasurableSet.univ]
      simp
    · rw [HistoryWeights.joint, Measure.map_apply hjoint MeasurableSet.univ]
      simp
  · intro A hA
    have hm := measurable_density_map_apply (μ := h.reference) hd (T := Prod.snd) measurable_snd hA
    have hc : Measurable (fun z : D => (z : r)) := measurable_subtype_coe
    simpa [HistoryWeights.law, Function.comp_def] using hm.comp hc
  · intro A hA
    exact (measurable_density_map_apply (μ := h.reference) hd hu hA).comp measurable_subtype_coe
  · intro A hA
    exact (measurable_density_map_apply (μ := h.reference) hd measurable_id hA).comp
      measurable_subtype_coe

end SigmaModel
