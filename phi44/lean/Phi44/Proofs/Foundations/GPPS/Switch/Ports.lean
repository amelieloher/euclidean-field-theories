module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Data.List.NodupEquivFin

/-! # Numbered ports and actual vertices

The block law in GPPS Definition 3.33 uses an ordered list of labels for
each colour. The chosen order in the port reader enumerates
exactly the existing labels, once each.
-/

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

private noncomputable def neighbors {V : Type} [Encodable V] (U : Finset V) :
    List (Option V) := by
  classical
  exact (((insert (none : Option V) (U.image some)).image Encodable.encode).sort (· ≤ ·))
    |>.filterMap (Encodable.decode (α := Option V))

private theorem neighbors_perm {V : Type} [Encodable V] (U : Finset V) :
    (neighbors U).Perm (by classical exact (insert (none : Option V) (U.image some)).toList) := by
  classical
  let S := insert (none : Option V) (U.image some)
  have hp : ((S.image Encodable.encode).sort (· ≤ ·)).Perm (S.toList.map Encodable.encode) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (S.nodup_toList.map Encodable.encode_injective)).mpr fun a => ?_
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_map, Finset.mem_toList]
  simpa [neighbors, S, List.filterMap_map, Function.comp_def, Encodable.encodek] using
    hp.filterMap (Encodable.decode (α := Option V))

private noncomputable def external {V : Type} (n : Current (Option V)) (x : V)
    (y : Option V) : List (Port V) := by
  classical
  exact if y = some x then [] else (List.range (n s(some x, y))).map (fun i => .inl (y, i))

private theorem mem_external {V : Type} (n : Current (Option V)) (x : V) (y : Option V)
    (p : Port V) :
    p ∈ external n x y ↔ ∃ i, y ≠ some x ∧ i < n s(some x, y) ∧ p = .inl (y, i) := by
  classical
  by_cases h : y = some x
  · simp [external, h]
  · simp [external, h, eq_comm]

private theorem ports_eq {V : Type} [Encodable V] (U : Finset V) (n : Current (Option V))
    (A : Moment V) (x : V) :
    portList U n A x =
      (neighbors U).flatMap (external n x) ++ (List.range (A x)).map Sum.inr := by
  classical
  rfl

/-- An external port exists if its neighbour is listed, is distinct from the
site itself, and that bond has the required copy. -/
public theorem mem_portList_external {V : Type} [Encodable V] (U : Finset V)
    (n : Current (Option V)) (A : Moment V) (x : V) (y : Option V) (i : ℕ) :
    Sum.inl (y, i) ∈ portList U n A x ↔
      y.elim True (· ∈ U) ∧ y ≠ some x ∧ i < n s(some x, y) := by
  classical
  rw [ports_eq]
  simp only [List.mem_append, List.mem_flatMap, mem_external, List.mem_map, List.mem_range,
    reduceCtorEq, and_false, exists_false, or_false, Sum.inl.injEq, Prod.mk.injEq]
  simp only [(neighbors_perm U).mem_iff, Finset.mem_toList]
  constructor
  · rintro ⟨z, hz, j, hzx, hj, rfl, rfl⟩
    refine ⟨?_, hzx, hj⟩
    cases y with
    | none => exact True.intro
    | some y => simpa using hz
  · rintro ⟨hy, hxy, hi⟩
    refine ⟨y, ?_, i, hxy, hi, rfl, rfl⟩
    cases y with
    | none => simp
    | some y => simpa using hy

/-- The internal ports are exactly the numbered moment insertions. -/
@[simp] public theorem mem_portList_internal {V : Type} [Encodable V] (U : Finset V)
    (n : Current (Option V)) (A : Moment V) (x : V) (i : ℕ) :
    Sum.inr i ∈ portList U n A x ↔ i < A x := by
  classical
  rw [ports_eq]
  simp [mem_external]

/-- Every port occurs at most once in the fixed reader. -/
public theorem portList_nodup {V : Type} [Encodable V] (U : Finset V)
    (n : Current (Option V)) (A : Moment V) (x : V) :
    (portList U n A x).Nodup := by
  classical
  rw [ports_eq, List.nodup_append']
  have hL : (neighbors U).Nodup := (neighbors_perm U).nodup_iff.mpr (Finset.nodup_toList _)
  refine ⟨?_, List.nodup_range.map Sum.inr_injective, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun y _ => ?_, hL.pairwise_of_forall_ne (fun y _ z _ hne => ?_)⟩
    · by_cases h : y = some x
      · simp [external, h]
      · simp only [external, h, ite_false]
        exact List.nodup_range.map (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)
    · change List.Disjoint (external n x y) (external n x z)
      rw [List.disjoint_left]
      intro p hp hq
      obtain ⟨i, _, _, rfl⟩ := (mem_external n x y p).mp hp
      obtain ⟨j, _, _, he⟩ := (mem_external n x z _).mp hq
      exact hne (Prod.mk.inj (Sum.inl.inj he)).1
  · rw [List.disjoint_left]
    intro p hp hq
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, _, _, rfl⟩ := (mem_external n x y p).mp hy
    simp at hq

/-- The local numbered label set is identified with the ports themselves. -/
public noncomputable def portEquiv {V : Type} [Encodable V] (U : Finset V)
    (n : Current (Option V)) (A : Moment V) (x : V) :
    Fin (portList U n A x).length ≃ {p // p ∈ portList U n A x} :=
  by classical exact List.Nodup.getEquiv _ (portList_nodup U n A x)

end Phi44.Proofs.GPPS.Switch
