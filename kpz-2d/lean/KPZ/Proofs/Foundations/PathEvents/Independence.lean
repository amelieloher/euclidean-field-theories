module

public import KPZ.Statements.Foundations.PathEvents
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! # Independence of events with almost-everywhere representatives -/

open MeasureTheory ProbabilityTheory Set Filter

namespace KPZ.Foundations

/-- Independence transfers from the restriction fields to the represented events. -/
public theorem indepSetOfAEEq : IndepSetOfAEEq.Stmt := by
  intro Ω mΩ P hP ι m hm A hA
  classical
  choose B hB hAB using hA
  apply (iIndepSet_iff A P).2
  intro s f hf
  have hrep (i : ι) (hi : i ∈ s) :
      ∃ U : Set Ω, MeasurableSet[m i] U ∧ f i =ᵐ[P] U := by
    rcases measurableSet_generateFrom_singleton_iff.mp (hf i hi) with h | h | h | h
    · exact ⟨∅, @MeasurableSet.empty Ω (m i), h.eventuallyEq⟩
    · exact ⟨B i, hB i, h.eventuallyEq.trans (hAB i)⟩
    · refine ⟨(B i)ᶜ, @MeasurableSet.compl Ω (B i) (m i) (hB i), ?_⟩
      rw [h]
      filter_upwards [hAB i] with x hx using congrArg Not hx
    · exact ⟨univ, @MeasurableSet.univ Ω (m i), h.eventuallyEq⟩
  choose U hU hEq using hrep
  let V (i : ι) : Set Ω := if hi : i ∈ s then U i hi else ∅
  have hV (i : ι) (hi : i ∈ s) : MeasurableSet[m i] (V i) := by
    simpa only [V, dite_eq_left hi] using hU i hi
  have hFV (i : ι) (hi : i ∈ s) : f i =ᵐ[P] V i := by
    simpa only [V, dite_eq_left hi] using hEq i hi
  have hInter : (⋂ i ∈ s, f i) =ᵐ[P] (⋂ i ∈ s, V i) := by
    have hall : ∀ᵐ x ∂P, ∀ i : s, (x ∈ f i) = (x ∈ V i) :=
      ae_all_iff.2 fun i => hFV i i.property
    filter_upwards [hall] with x hx
    simp only [mem_iInter]
    exact propext ⟨fun h i hi => (hx ⟨i, hi⟩).mp (h i hi),
      fun h i hi => (hx ⟨i, hi⟩).mpr (h i hi)⟩
  rw [measure_congr hInter, hm.meas_biInter hV]
  exact Finset.prod_congr rfl fun i hi => (measure_congr (hFV i hi)).symm

end KPZ.Foundations
