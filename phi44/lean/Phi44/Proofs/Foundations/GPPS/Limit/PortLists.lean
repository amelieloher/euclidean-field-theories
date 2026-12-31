module

public import Phi44.Proofs.Foundations.GPPS.Limit.LocalTangling

/-! # The finite list of present labels at a sourceless block -/

open scoped Function Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private noncomputable def orderedNeighbours {V : Type} [Encodable V] (U : Finset V) :
    List (Option V) :=
  (((insert (none : Option V) (U.image some)).image Encodable.encode).sort).filterMap Encodable.decode

private theorem orderedNeighbours_perm {V : Type} [Encodable V] (U : Finset V) :
    (orderedNeighbours U).Perm (insert (none : Option V) (U.image some)).toList := by
  classical
  let S := insert (none : Option V) (U.image some)
  have hp : ((S.image Encodable.encode).sort).Perm (S.toList.map Encodable.encode) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ (· ≤ ·))
      (S.nodup_toList.map Encodable.encode_injective)).mpr fun _ => ?_
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_map, Finset.mem_toList]
  simpa [orderedNeighbours, S, List.filterMap_map, Function.comp_def, Encodable.encodek] using
    hp.filterMap (Encodable.decode (α := Option V))

private noncomputable def endpointPorts {V : Type} (x : V)
    (n : Current (Option V)) (y : Option V) : List (Port V) :=
  if y = some x then [] else (List.range (n s(some x, y))).map (fun i => .inl (y, i))

private theorem portList_as_endpointPorts {V : Type} [Encodable V]
    (U : Finset V) (n : Current (Option V)) (x : V) :
    portList U n 0 x = (orderedNeighbours U).flatMap (endpointPorts x n) := by
  unfold portList
  simp only [Pi.zero_apply, List.range_zero, List.map_nil, List.append_nil]
  rfl

private theorem mem_endpointPorts {V : Type} {x : V} {n : Current (Option V)} {y : Option V}
    {p : Port V} :
    p ∈ endpointPorts x n y ↔ ∃ i : ℕ, p = .inl (y, i) ∧ y ≠ some x ∧ i < n s(some x, y) := by
  by_cases h : y = some x
  · simp [endpointPorts, h]
  · simp only [endpointPorts, h, ite_false, List.mem_map, List.mem_range]
    exact exists_congr fun _ => ⟨fun ⟨hi, hp⟩ => ⟨hp.symm, h, hi⟩,
      fun ⟨hp, _, hi⟩ => ⟨hi, hp.symm⟩⟩

/-- The list contains exactly the existing non-diagonal copies at the
ordinary site, with no source labels in the sourceless case. -/
public theorem mem_sourceless_portList {V : Type} [Encodable V] (U : Finset V)
    (n : Current (Option V)) (x : V) (p : Port V) :
    p ∈ portList U n 0 x ↔ ∃ (y : Option V) (i : ℕ), p = .inl (y, i) ∧
      y.elim True (· ∈ U) ∧ y ≠ some x ∧ i < n s(some x, y) := by
  rw [portList_as_endpointPorts, List.mem_flatMap]
  refine exists_congr fun y => ?_
  have h : y ∈ orderedNeighbours U ↔ y.elim True (· ∈ U) := by
    rw [(orderedNeighbours_perm U).mem_iff, Finset.mem_toList]
    cases y <;> simp
  rw [h, mem_endpointPorts]
  exact ⟨fun ⟨hy, i, hp, hn, hi⟩ => ⟨i, hp, hy, hn, hi⟩,
    fun ⟨i, hp, hy, hn, hi⟩ => ⟨hy, i, hp, hn, hi⟩⟩

/-- The numbered list has no duplicated labels. -/
public theorem sourceless_portList_nodup {V : Type} [Encodable V]
    (U : Finset V) (n : Current (Option V)) (x : V) :
    (portList U n 0 x).Nodup := by
  rw [portList_as_endpointPorts]
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro y _
    unfold endpointPorts
    split_ifs
    · exact List.nodup_nil
    · exact List.nodup_range.map fun i j he => congrArg Prod.snd (Sum.inl.inj he)
  · have hn := (orderedNeighbours_perm U).nodup_iff.mpr (Finset.nodup_toList _)
    apply hn.imp
    intro y z h
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, rfl, _, _⟩ := mem_endpointPorts.mp hp
    obtain ⟨j, hj, _, _⟩ := mem_endpointPorts.mp hq
    exact h (congrArg Prod.fst (Sum.inl.inj hj))

/-- The labelled matrix vanishes when either endpoint is absent. -/
public theorem blockMatrix_present {V : Type} {L R : List (Port V)}
    {t : LocalTangling L.length R.length} {p q : ColouredPort V}
    (h : blockMatrix L R t p q = true) :
    p.2 ∈ (if p.1 then R else L) ∧ q.2 ∈ (if q.1 then R else L) := by
  classical
  constructor
  · by_contra hn
    cases hp : p.1 <;> simp [hp, blockMatrix, List.idxOf_lt_length_iff] at hn h
    all_goals simp [hn] at h
  · by_contra hn
    cases hq : q.1 <;> simp only [hq, Bool.false_eq_true, ite_false, ite_true] at hn
    all_goals
      have hh := (not_congr List.idxOf_lt_length_iff).mpr hn
      cases hp : p.1 <;> simp [blockMatrix, hp, hq, hh] at h

/-- A true entry in an extended finite-volume matrix names two ports
that actually occur in the finite block. -/
public theorem labelTanglings_present {V : Type} [Encodable V] {U : Finset V}
    {n m : Current (Option V)} {τ : LocalTanglings U n m 0 0}
    {x : V} {p q : ColouredPort V} (h : (labelTanglings U n m 0 0 τ).2 x p q = true) :
    p.2 ∈ portList U (if p.1 then m else n) 0 x ∧
      q.2 ∈ portList U (if q.1 then m else n) 0 x := by
  classical
  by_cases hx : x ∈ U
  · have hb := labelTanglings_block τ (⟨x, hx⟩ : U)
    change (labelTanglings U n m 0 0 τ).2 (⟨x, hx⟩ : U).val p q = true at h
    rw [hb] at h
    obtain ⟨hp, hq⟩ := blockMatrix_present h
    cases hp' : p.1 <;> cases hq' : q.1 <;> simpa [hp', hq'] using And.intro hp hq
  · simp [labelTanglings, hx] at h

end Phi44.Proofs.GPPSLimit
