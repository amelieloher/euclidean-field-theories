module

public import Phi44.Proofs.Foundations.GPPS.Limit.ObservedFactor
public import Phi44.Proofs.Foundations.GPPS.Limit.PortLists

/-! # Translation of the labelled incident copies -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

@[expose] public def translatePort (a : Site) : Port Site ≃ Port Site :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.optionCongr (Equiv.addRight a)) (Equiv.refl _)) (Equiv.refl _)

public theorem translatePort_coloured (a : Site) (p : ColouredPort Site) :
    shiftPort a p = (p.1, translatePort a p.2) := by
  rcases p with ⟨c, p | i⟩
  · rcases p with ⟨y, i⟩
    cases y <;> rfl
  · rfl

public theorem mem_translated_neighbours (a x y : Site) :
    y + a ∈ latticeNeighbours (x + a) ↔ y ∈ latticeNeighbours x := by
  simp only [mem_latticeNeighbours]
  refine exists_congr fun k => or_congr ?_ ?_
  · rw [add_right_comm x a (unitVec k), add_right_cancel_iff]
  · rw [add_sub_right_comm, add_right_cancel_iff]

public theorem latticeIncident_shift (a x : Site) :
    (latticeIncident x).map (edgeTranslation a).toEmbedding = latticeIncident (x + a) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image.mpr ⟨y + a, (mem_translated_neighbours a x y).mpr hy, rfl⟩
  · intro he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    let z := y - a
    have hz : z + a = y := sub_add_cancel y a
    have hh : z ∈ latticeNeighbours x := (mem_translated_neighbours a x z).mp (hz.symm ▸ hy)
    exact Finset.mem_map.mpr ⟨s(some x, some z), Finset.mem_image_of_mem _ hh, by
      change s(some (x + a), some (z + a)) = _
      rw [hz]⟩

private theorem mem_assignedPorts (x : Site) (n : Current (Option Site)) (p : Port Site) :
    p ∈ assignedPorts x n ↔ ∃ (y : Site) (i : ℕ), p = .inl (some y, i) ∧
      y ∈ latticeNeighbours x ∧ i < n s(some x, some y) := by
  unfold assignedPorts
  rw [mem_sourceless_portList]
  constructor
  · rintro ⟨y, i, rfl, hy, hne, hi⟩
    cases y with
    | none =>
      have hN : s(some x, (none : Option Site)) ∉ latticeIncident x := by
        intro h
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h
        rcases Sym2.eq_iff.mp hz with h | h
        · exact Option.some_ne_none _ h.2
        · exact Option.some_ne_none _ h.1
      rw [selectCurrent_apply, ite_eq_right hN] at hi
      omega
    | some y =>
      have he : s(some x, some y) ∈ latticeIncident x := Finset.mem_image_of_mem _ hy
      rw [selectCurrent_apply, ite_eq_left he] at hi
      exact ⟨y, i, rfl, hy, hi⟩
  · rintro ⟨y, i, rfl, hy, hi⟩
    have he : s(some x, some y) ∈ latticeIncident x := Finset.mem_image_of_mem _ hy
    refine ⟨some y, i, rfl, hy, fun h => ne_of_mem_latticeNeighbours hy (Option.some.inj h).symm, ?_⟩
    rwa [selectCurrent_apply, ite_eq_left he]

public theorem assignedPorts_shift (a x : Site) (n : Current (Option Site)) (p : Port Site) :
    p ∈ assignedPorts x n ↔ translatePort a p ∈ assignedPorts (x + a) (translatedAssignment a n) := by
  rw [mem_assignedPorts, mem_assignedPorts]
  constructor
  · rintro ⟨y, i, rfl, hy, hi⟩
    refine ⟨y + a, i, rfl, (mem_translated_neighbours a x y).mpr hy, ?_⟩
    change i < translatedAssignment a n (moveEdge a s(some x, some y))
    rwa [translatedAssignment_apply]
  · rintro ⟨y, i, hp, hy, hi⟩
    let z := y - a
    have hz : z + a = y := sub_add_cancel y a
    have hpp : translatePort a (.inl (some z, i)) = .inl (some y, i) := by
      change Sum.inl (some (z + a), i) = _
      rw [hz]
    refine ⟨z, i, (translatePort a).injective (hp.trans hpp.symm),
      (mem_translated_neighbours a x z).mp (hz.symm ▸ hy), ?_⟩
    rw [← hz] at hi
    change i < translatedAssignment a n (moveEdge a s(some x, some z)) at hi
    rwa [translatedAssignment_apply] at hi

public theorem measurable_pullBlock (a : Site) :
    Measurable (fun M : BlockMatrix => fun p q => M (shiftPort a p) (shiftPort a q)) :=
  Measurable.of_eval fun p => Measurable.of_eval fun q =>
    (measurable_pi_apply (shiftPort a q)).comp (measurable_pi_apply (shiftPort a p))

end Phi44.Proofs.GPPSLimit
