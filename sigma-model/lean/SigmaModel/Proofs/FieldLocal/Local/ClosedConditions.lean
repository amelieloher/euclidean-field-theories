module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Simultaneous almost-everywhere closed conditions for `FieldLocalVersions` (L8297, L8313)



-/

public section

open MeasureTheory Filter Topology

namespace SigmaModel

namespace FieldLocalProof

/-- A closed condition given by a family of closed sets holds a.e. if each one does. -/
theorem ae_mem_iInter {S : Type*} [TopologicalSpace S] [SecondCountableTopology S] {ι : Type*}
    (C : ι → Set S) (hC : ∀ i, IsClosed (C i)) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → S) (h : ∀ i, ∀ᵐ o ∂P, Y o ∈ C i) : ∀ᵐ o ∂P, ∀ i, Y o ∈ C i := by
  obtain ⟨s, hs, hU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i => (C i)ᶜ)
    fun i => (hC i).isOpen_compl
  let : Countable s := hs.to_subtype
  filter_upwards [ae_all_iff.mpr fun i : s => h i] with o ho i
  by_contra hne
  have : Y o ∈ ⋃ i ∈ s, (C i)ᶜ := by rw [hU]; exact Set.mem_iUnion.mpr ⟨i, hne⟩
  obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp this
  exact hj' (ho ⟨j, hj⟩)

end FieldLocalProof

end SigmaModel
