module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Countable generation of countable products

A general fact used for `CalMGFPinsker`, P2:L4771–4778: the product of countably many countably
generated measurable spaces is countably generated.
-/

public section

open MeasurableSpace

namespace SigmaModel

/-- The product of countably many countably generated measurable spaces is countably generated. -/
theorem countablyGenerated_pi_of_countable {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, CountablyGenerated (X i)] :
    CountablyGenerated (∀ i, X i) := by
  refine ⟨⟨⋃ i, Set.preimage (fun z : ∀ i, X i => z i) '' countableGeneratingSet (X i),
    Set.countable_iUnion fun i => (countable_countableGeneratingSet).image _, ?_⟩⟩
  rw [← iSup_generateFrom]
  refine iSup_congr fun i => ?_
  rw [← comap_generateFrom, generateFrom_countableGeneratingSet]

end SigmaModel
