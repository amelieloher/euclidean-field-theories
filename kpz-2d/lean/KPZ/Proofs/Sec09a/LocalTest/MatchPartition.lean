module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Assigning each match to its first test

The endpoint sets are Borel and the finite partition is disjoint
(Step 5 of the proof of Lemma 9.10). The order is induced by a fixed natural number
encoding of the integer indices.
-/

open Filter MeasureTheory ProbabilityTheory Set

namespace KPZ.LocalTest

public abbrev TestIndex := (Fin 2 → ℤ) × (Fin 2 → ℤ)

/-- The two inequalities for a match, in the lifted plane. -/
@[expose] public def matchEnds (i : TestIndex) : Set (Plane × Plane) :=
  {z | ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • z.1 + z.2) - latticePoint i.1‖ ≤ 1 ∧
    ‖(2 : ℝ) • (z.2 - z.1) - latticePoint i.2‖ ≤ 1}

public theorem measurableSet_matchEnds (i : TestIndex) : MeasurableSet (matchEnds i) := by
  have h₁ : Measurable (fun z : Plane × Plane =>
      ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • z.1 + z.2) - latticePoint i.1‖) := by fun_prop
  have h₂ : Measurable (fun z : Plane × Plane =>
      ‖(2 : ℝ) • (z.2 - z.1) - latticePoint i.2‖) := by fun_prop
  exact (measurableSet_le h₁ measurable_const).inter (measurableSet_le h₂ measurable_const)

/-- All pairs matched by an index of the list. -/
@[expose] public def matchingEnds (L : Finset TestIndex) : Set (Plane × Plane) :=
  ⋃ i ∈ L, matchEnds i

public theorem measurableSet_matchingEnds (L : Finset TestIndex) : MeasurableSet (matchingEnds L) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurableSet_matchEnds i

/-- The pairs assigned to a given index have no smaller matching index in the list. -/
@[expose] public def assignedEnds (L : Finset TestIndex) (i : TestIndex) : Set (Plane × Plane) :=
  matchEnds i \ ⋃ j ∈ L, ⋃ _ : Encodable.encode j < Encodable.encode i, matchEnds j

public theorem measurableSet_assignedEnds (L : Finset TestIndex) (i : TestIndex) :
    MeasurableSet (assignedEnds L i) :=
  (measurableSet_matchEnds i).diff
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => measurableSet_matchEnds j)

public theorem assignedEnds_subset (L : Finset TestIndex) (i : TestIndex) :
    assignedEnds L i ⊆ matchEnds i := sdiff_subset

public theorem assignedEnds_disjoint (L : Finset TestIndex) :
    (↑L : Set TestIndex).PairwiseDisjoint (assignedEnds L) := by
  intro i hi j hj hij
  have he : Encodable.encode i ≠ Encodable.encode j := fun h => hij (Encodable.encode_injective h)
  rcases lt_or_gt_of_ne he with h | h
  · exact disjoint_left.2 fun z hz hz' =>
      hz'.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, mem_iUnion.2 ⟨h, hz.1⟩⟩⟩)
  · exact disjoint_left.2 fun z hz hz' =>
      hz.2 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, mem_iUnion.2 ⟨h, hz'.1⟩⟩⟩)

public theorem iUnion_assignedEnds (L : Finset TestIndex) :
    (⋃ i ∈ L, assignedEnds L i) = matchingEnds L := by
  classical
  ext z
  simp only [matchingEnds, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, hi, hz.1⟩
  · rintro ⟨i, hi, hz⟩
    let T := (L.filter fun j => z ∈ matchEnds j).image Encodable.encode
    have hT : T.Nonempty := ⟨Encodable.encode i, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hi, hz⟩)⟩
    obtain ⟨j, hj, hjmin⟩ := Finset.mem_image.1 (Finset.min'_mem T hT)
    obtain ⟨hjL, hjz⟩ := Finset.mem_filter.1 hj
    refine ⟨j, hjL, hjz, ?_⟩
    intro h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨hkL, hk'⟩ := mem_iUnion.1 hk
    obtain ⟨hlt, hkz⟩ := mem_iUnion.1 hk'
    have hk : Encodable.encode k ∈ T := Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hkL, hkz⟩)
    exact (not_lt_of_ge (hjmin.symm ▸ Finset.min'_le T _ hk)) hlt

public theorem sum_measure_assignedEnds (L : Finset TestIndex) (μ : Measure (Plane × Plane)) :
    (∑ i ∈ L, μ (assignedEnds L i)) = μ (matchingEnds L) := by
  rw [← iUnion_assignedEnds, measure_biUnion_finset (assignedEnds_disjoint L)
    (fun i _ => measurableSet_assignedEnds L i)]

end KPZ.LocalTest
