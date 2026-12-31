module

public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Topology.Compactness.Lindelof

/-! A simultaneous almost-sure closed constraint lemma, used at L8297–L8304. -/

public section

open MeasureTheory Set

namespace SigmaModel

/-- A family of closed constraints on a second-countable space holds simultaneously
almost surely if each individual constraint holds almost surely. -/
theorem ae_forall_mem_closed {Ω S ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [SecondCountableTopology S] {P : Measure Ω}
    {Z : Ω → S} {F : ι → Set S} (hc : ∀ i, IsClosed (F i))
    (h : ∀ i, ∀ᵐ o ∂P, Z o ∈ F i) :
    ∀ᵐ o ∂P, ∀ i, Z o ∈ F i := by
  classical
  obtain ⟨s, hs, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof (⋃ i, (F i)ᶜ)).elim_countable_subcover
      (fun i => (F i)ᶜ) (fun i => (hc i).isOpen_compl) (subset_refl _)
  let : Countable s := hs.to_subtype
  filter_upwards [ae_all_iff.mpr (fun i : s => h i)] with o ho
  intro i
  by_contra hi
  have hz : Z o ∈ ⋃ i, (F i)ᶜ := mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hsub hz)
  exact hj' (ho ⟨j, hj⟩)

end SigmaModel
