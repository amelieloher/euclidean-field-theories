module

public import Phi44.Proofs.Foundations.GPPS.Switch.PortPlacement
public import Phi44.Proofs.Foundations.GPPS.Switch.BlockTransport
public import Phi44.Proofs.Foundations.GPPS.Switch.GraphTest
import all Phi44.Proofs.Foundations.GPPS.Switch.Reader
import all Phi44.Proofs.Foundations.GPPS.Switch.Ports

/-! # The port graph at a disjoint microscopic placement -/

open Filter Relation
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} [Encodable V] {U : Finset V} {ghost : Bool} {N : ℕ}
    {n m : Current (Option V)} {A B : Moment V}

/-- Two exterior assignments with no collisions between any ordinary labels.
The second list starts immediately after the first list of moment marks. -/
public structure DisjointWords (U : Finset V) (ghost : Bool) (N : ℕ)
    (n m : Current (Option V)) (A B : Moment V) where
  hn : Supported U ghost n
  hm : Supported U ghost m
  fits : ∀ x ∈ U, A x + B x ≤ N
  first : Words N n
  second : Words N m
  inj : ∀ x : U, Function.Injective (Sum.elim
    (placedPort hn 0 A (fun x hx => by have := fits x hx; simp; omega) first x)
    (placedPort hm A B fits second x))

namespace DisjointWords

variable (p : DisjointWords U ghost N n m A B)

include p in
private theorem fitsFirst : ∀ x ∈ U, (0 : Moment V) x + A x ≤ N := by
  intro x hx
  have := p.fits x hx
  simp
  omega

/-- The sitewise assignment, in the order of the port reader. -/
public noncomputable def marking (x : U) :
    Fin (portList U n A x).length ⊕ Fin (portList U m B x).length ↪ Fin N :=
  (Equiv.sumCongr (portEquiv U n A x) (portEquiv U m B x)).toEmbedding.trans
    ⟨_, p.inj x⟩

/-- The sum of the assembled currents associated to two families of internal
currents. -/
@[expose] public noncomputable def total (r s : U → Current (Fin N)) :
    Current (Option (V × Fin N)) :=
  packWord p.hn r p.first + packWord p.hm s p.second

/-- The relation matrices obtained from the two internal currents. -/
public noncomputable def partitions (r s : U → Current (Fin N)) : LocalTanglings U n m A B :=
  fun x => placedAtom (p.marking x) (r x + s x)

private theorem local_step_iff (r s : U → Current (Fin N)) (x : U) (i j : Fin N) :
    microInterior (p.total r s) (some (x.val, i)) (some (x.val, j)) ↔
      i ≠ j ∧ 0 < (r x + s x) s(i, j) := by
  change (blockSite (some (x.val, i)) = blockSite (some (x.val, j)) ∧
    some (x.val, i) ≠ some (x.val, j) ∧
    0 < (p.total r s) s(Lifts.inBlock x.val i, Lifts.inBlock x.val j)) ↔ _
  rw [total, Finsupp.add_apply, packWord_internal_apply, packWord_internal_apply,
    Finsupp.add_apply]
  simp [blockSite]

private theorem local_connected_iff (r s : U → Current (Fin N)) (x : U) (i j : Fin N) :
    ReflTransGen (microInterior (p.total r s)) (some (x.val, i)) (some (x.val, j)) ↔
      IsingConnected Finset.univ (r x + s x) i j := by
  constructor
  · intro h
    suffices ∃ k : Fin N, some (x.val, j) = some (x.val, k) ∧
        IsingConnected Finset.univ (r x + s x) i k by
      obtain ⟨k, hk, h⟩ := this
      have hj := (Prod.mk.inj (Option.some.inj hk)).2
      exact hj ▸ h
    generalize hb : (some (x.val, j) : Option (V × Fin N)) = b at h ⊢
    clear hb j
    induction h with
    | refl => exact ⟨i, rfl, ReflTransGen.refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨k, rfl, hik⟩ := ih
      have hsite := hab.1
      cases b with
      | none => contradiction
      | some b =>
        obtain ⟨y, l⟩ := b
        have hxy : x.val = y := Option.some.inj hsite
        subst y
        have hh := (p.local_step_iff r s x k l).mp hab
        exact ⟨l, rfl, hik.tail ⟨Finset.mem_univ _, Finset.mem_univ _, hh⟩⟩
  · intro h
    exact ReflTransGen.lift (fun j => some (x.val, j))
      (fun a b hab => (p.local_step_iff r s x a b).mpr hab.2.2) _ _ h

private theorem exterior_iff_copy (r s : U → Current (Fin N)) (u v : Option (V × Fin N))
    (hsite : blockSite u ≠ blockSite v) :
    microExterior (p.total r s) u v ↔
      (∃ (e : n.support) (i : Fin (n e.val)), (p.first e i).val = s(u, v)) ∨
      (∃ (e : m.support) (i : Fin (m e.val)), (p.second e i).val = s(u, v)) := by
  have hn : ¬ (s(u, v).map blockSite).IsDiag := hsite
  have he : u ≠ v := fun h => hsite (congrArg blockSite h)
  change (blockSite u ≠ blockSite v ∧ u ≠ v ∧ 0 < p.total r s s(u, v)) ↔ _
  rw [total, Finsupp.add_apply, Nat.add_pos_iff_pos_or_pos,
    packWord_external_pos_iff p.hn _ _ _ hn, packWord_external_pos_iff p.hm _ _ _ hn]
  exact (and_iff_right hsite).trans (and_iff_right he)

private abbrev PortAt {U : Finset V} (x : U) :=
  {a // a ∈ portList U n A x} ⊕ {b // b ∈ portList U m B x}

private abbrev Active (U : Finset V) (ghost : Bool) (n m : Current (Option V)) (A B : Moment V) := {a : Option ((x : U) × PortAt (n := n) (m := m) (A := A) (B := B) x) //
  a = none → ghost = true}

private noncomputable def placeAt (x : U) (v : PortAt (n := n) (m := m) (A := A) (B := B) x) : Fin N :=
  Sum.elim (placedPort p.hn 0 A p.fitsFirst p.first x)
    (placedPort p.hm A B p.fits p.second x) v

private theorem placeAt_inj (x : U) : Function.Injective (p.placeAt x) := p.inj x

private def colouredAt (x : U)
    (v : PortAt (n := n) (m := m) (A := A) (B := B) x) : ColouredPort V :=
  v.elim (fun a => (false, a.val)) (fun b => (true, b.val))

private noncomputable def activeMicro
    (v : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) :
    Option (V × Fin N) :=
  v.val.map (fun v => (v.1.val, p.placeAt v.1 v.2))

private def activeColour
    (v : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) :
    TangledVertex V (ColouredPort V) :=
  v.val.map (fun v => (v.1.val, colouredAt v.1 v.2))

private theorem activeMicro_inj : Function.Injective p.activeMicro := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  apply Subtype.ext
  cases a with
  | none => cases b <;> first | rfl | contradiction
  | some a =>
    cases b with
    | none => contradiction
    | some b =>
      obtain ⟨x, i⟩ := a
      obtain ⟨y, j⟩ := b
      have hh := Prod.mk.inj (Option.some.inj h)
      have hxy : x = y := Subtype.ext hh.1
      subst y
      exact congrArg some (congrArg (Sigma.mk x) (p.placeAt_inj x hh.2))

private theorem colouredAt_inj (x : U) :
    Function.Injective (colouredAt (n := n) (m := m) (A := A) (B := B) x) := by
  rintro (a | b) (c | d) h
  · exact congrArg Sum.inl (Subtype.ext (Prod.mk.inj h).2)
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · exact congrArg Sum.inr (Subtype.ext (Prod.mk.inj h).2)

private theorem activeColour_inj :
    Function.Injective (activeColour (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  apply Subtype.ext
  cases a with
  | none => cases b <;> first | rfl | contradiction
  | some a =>
    cases b with
    | none => contradiction
    | some b =>
      obtain ⟨x, i⟩ := a
      obtain ⟨y, j⟩ := b
      have hh := Prod.mk.inj (Option.some.inj h)
      have hxy : x = y := Subtype.ext hh.1
      subst y
      exact congrArg some (congrArg (Sigma.mk x) (colouredAt_inj x hh.2))

private theorem live_external_of_port {n' : Current (Option V)} (hn' : Supported U ghost n')
    (D : Moment V) (x : U) (y : Option V) (i : ℕ)
    (hp : Sum.inl (y, i) ∈ portList U n' D x) :
    y.elim (ghost = true) (· ∈ (U : Set V)) ∧ y ≠ some x.val ∧ i < n' s(some x.val, y) := by
  obtain ⟨_, hy, hi⟩ := (mem_portList_external U n' D x y i).mp hp
  have he : s(some x.val, y) ∈ n'.support := Finsupp.mem_support_iff.mpr (by omega)
  exact ⟨(hn' _ he).2 y (Sym2.mem_mk_right _ _), hy, hi⟩

private theorem port_of_live_external {n' : Current (Option V)}
    (D : Moment V) (x : V) (y : Option V) (i : ℕ) :
    (y.elim (ghost = true) (· ∈ (U : Set V)) ∧ y ≠ some x ∧ i < n' s(some x, y)) →
      Sum.inl (y, i) ∈ portList U n' D x := by
  rintro ⟨hy, hne, hi⟩
  refine (mem_portList_external U n' D x y i).mpr ⟨?_, hne, hi⟩
  cases y with
  | none => exact True.intro
  | some y => exact hy

private theorem activeColour_live (r s : U → Current (Fin N))
    (v : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) :
    activeColour v ∈ (tangledGraph U ghost (labelTanglings U n m A B (p.partitions r s)) A B).vertices := by
  obtain ⟨_ | ⟨x, a | b⟩, hv⟩ := v
  · exact hv rfl
  · obtain ⟨⟨y, i⟩ | i, hi⟩ := a
    · exact ⟨x.property, live_external_of_port p.hn A x y i hi⟩
    · exact ⟨x.property, (mem_portList_internal U n A x i).mp hi⟩
  · obtain ⟨⟨y, i⟩ | i, hi⟩ := b
    · exact ⟨x.property, live_external_of_port p.hm B x y i hi⟩
    · exact ⟨x.property, (mem_portList_internal U m B x i).mp hi⟩

private theorem activeColour_surj (r s : U → Current (Fin N))
    (v : (tangledGraph U ghost (labelTanglings U n m A B (p.partitions r s)) A B).vertices) :
    ∃ a : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost),
      activeColour a = v.val := by
  obtain ⟨_ | ⟨x, c, q⟩, hv⟩ := v
  · exact ⟨⟨none, fun _ => hv⟩, rfl⟩
  · cases c <;> cases q
    · rename_i y
      exact ⟨⟨some ⟨⟨x, hv.1⟩, .inl ⟨.inl y, port_of_live_external A x y.1 y.2 hv.2⟩⟩,
        by simp⟩, rfl⟩
    · rename_i i
      exact ⟨⟨some ⟨⟨x, hv.1⟩, .inl ⟨.inr i, (mem_portList_internal U n A x i).mpr hv.2⟩⟩,
        by simp⟩, rfl⟩
    · rename_i y
      exact ⟨⟨some ⟨⟨x, hv.1⟩, .inr ⟨.inl y, port_of_live_external B x y.1 y.2 hv.2⟩⟩,
        by simp⟩, rfl⟩
    · rename_i i
      exact ⟨⟨some ⟨⟨x, hv.1⟩, .inr ⟨.inr i, (mem_portList_internal U m B x i).mpr hv.2⟩⟩,
        by simp⟩, rfl⟩

omit [Encodable V] in
private theorem bond_of_incident {n' : Current (Option V)} (hn' : Supported U ghost n')
    (w : Words N n') (e : n'.support) (j : Fin (n' e.val)) (u : Option (V × Fin N))
    (hu : u ∈ (w e j).val) :
    ∃ v, blockSite u ≠ blockSite v ∧ (w e j).val = s(u, v) := by
  obtain ⟨v, he⟩ := Sym2.mem_iff_exists.mp hu
  have hh : e.val = s(blockSite u, blockSite v) :=
    (w e j).property.symm.trans (congrArg (Sym2.map blockSite) he)
  exact ⟨v, fun h => (hn' e.val e.property).1 (hh.symm ▸ Sym2.mk_isDiag_iff.mpr h), he⟩

private theorem activeMicro_live (r s : U → Current (Fin N))
    (v : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) :
    p.activeMicro v ∈ keptPoints U ghost (A + B) (p.total r s) := by
  obtain ⟨_ | ⟨x, a | b⟩, hv⟩ := v
  · exact ⟨hv rfl, Or.inl True.intro⟩
  · rcases a with ⟨⟨y, i⟩ | i, hi⟩
    · obtain ⟨e, j, _, _, h⟩ := placedPort_external p.hn 0 A p.fitsFirst p.first x y i hi
      obtain ⟨v, hsite, hcopy⟩ := bond_of_incident p.hn p.first e j _ h
      exact ⟨x.property, Or.inr ⟨v, (p.exterior_iff_copy r s _ _ hsite).mpr
        (Or.inl ⟨e, j, hcopy⟩)⟩⟩
    · have h := placedPort_internal p.hn 0 A p.fitsFirst p.first x i hi
      have hh := (mem_portList_internal U n A x i).mp hi
      refine ⟨x.property, Or.inl ?_⟩
      change (placedPort p.hn 0 A p.fitsFirst p.first x ⟨.inr i, hi⟩).val < A x + B x
      simp only [Pi.zero_apply, zero_add] at h
      omega
  · rcases b with ⟨⟨y, i⟩ | i, hi⟩
    · obtain ⟨e, j, _, _, h⟩ := placedPort_external p.hm A B p.fits p.second x y i hi
      obtain ⟨v, hsite, hcopy⟩ := bond_of_incident p.hm p.second e j _ h
      exact ⟨x.property, Or.inr ⟨v, (p.exterior_iff_copy r s _ _ hsite).mpr
        (Or.inr ⟨e, j, hcopy⟩)⟩⟩
    · have h := placedPort_internal p.hm A B p.fits p.second x i hi
      have hh := (mem_portList_internal U m B x i).mp hi
      refine ⟨x.property, Or.inl ?_⟩
      change (placedPort p.hm A B p.fits p.second x ⟨.inr i, hi⟩).val < A x + B x
      omega

private theorem activeMicro_surj (r s : U → Current (Fin N))
    (v : keptPoints U ghost (A + B) (p.total r s)) :
    ∃ a : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost),
      p.activeMicro a = v.val := by
  obtain ⟨_ | ⟨x, i⟩, hv⟩ := v
  · exact ⟨⟨none, fun _ => hv.1⟩, rfl⟩
  · let z : U := ⟨x, hv.1⟩
    rcases hv.2 with hi | ⟨v, hv⟩
    · by_cases hA : i.val < A x
      · let hp := (mem_portList_internal U n A x i.val).mpr hA
        refine ⟨⟨some ⟨z, .inl ⟨.inr i.val, hp⟩⟩, by simp⟩,
          congrArg some (Prod.ext rfl (Fin.ext ?_))⟩
        exact (placedPort_internal p.hn 0 A p.fitsFirst p.first z _ hp).trans (zero_add _)
      · have hi' : i.val < A x + B x := hi
        let j := i.val - A x
        have hj : j < B x := by dsimp [j]; omega
        let hp := (mem_portList_internal U m B x j).mpr hj
        refine ⟨⟨some ⟨z, .inr ⟨.inr j, hp⟩⟩, by simp⟩,
          congrArg some (Prod.ext rfl (Fin.ext ?_))⟩
        exact (placedPort_internal p.hm A B p.fits p.second z j hp).trans
          (Nat.add_sub_of_le (Nat.le_of_not_gt hA))
    · rcases (p.exterior_iff_copy r s _ _ hv.1).mp hv with ⟨e, j, hej⟩ | ⟨e, j, hej⟩
      · have hh : some (x, i) ∈ (p.first e j).val := hej.symm ▸ Sym2.mem_mk_left _ _
        obtain ⟨hx, hsite⟩ := incident_copy_index p.hn p.first x e j i hh
        obtain ⟨hp, hp'⟩ := placement_of_incident_copy p.hn 0 A p.fitsFirst p.first z e j hx
        exact ⟨⟨some ⟨z, .inl ⟨_, hp⟩⟩, by simp⟩, congrArg some (Prod.ext rfl (hp'.trans hsite))⟩
      · have hh : some (x, i) ∈ (p.second e j).val := hej.symm ▸ Sym2.mem_mk_left _ _
        obtain ⟨hx, hsite⟩ := incident_copy_index p.hm p.second x e j i hh
        obtain ⟨hp, hp'⟩ := placement_of_incident_copy p.hm A B p.fits p.second z e j hx
        exact ⟨⟨some ⟨z, .inr ⟨_, hp⟩⟩, by simp⟩, congrArg some (Prod.ext rfl (hp'.trans hsite))⟩

private theorem active_site
    (v : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) :
    blockSite (p.activeMicro v) = (activeColour v).map Prod.fst := by
  obtain ⟨_ | ⟨x, i⟩, _⟩ := v <;> rfl

private theorem active_internal
    (v : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost))
    (x : V) (i : ℕ) :
    microLabel (A + B) (p.activeMicro v) = some (x, .inr i) ↔
      eraseColour n A (activeColour v) = some (x, .inr i) := by
  obtain ⟨_ | ⟨y, a | b⟩, _⟩ := v
  · simp [activeMicro, activeColour, microLabel, eraseColour]
  · obtain ⟨⟨z, j⟩ | j, hj⟩ := a
    · have hnot : ¬ (p.placeAt y (.inl ⟨.inl (z, j), hj⟩)).val < A y + B y := by
        intro h
        by_cases hA : (p.placeAt y (.inl ⟨.inl (z, j), hj⟩)).val < A y
        · let i := p.placeAt y (.inl ⟨.inl (z, j), hj⟩)
          let hp := (mem_portList_internal U n A y i.val).mpr hA
          have he : p.placeAt y (.inl ⟨.inr i.val, hp⟩) = i :=
            Fin.ext ((placedPort_internal p.hn 0 A p.fitsFirst p.first y _ hp).trans (zero_add _))
          have hh := p.placeAt_inj y he
          have hval : (Sum.inr i.val : Port V) = .inl (z, j) :=
            congrArg (fun a : {a // a ∈ portList U n A y} => a.val) (Sum.inl.inj hh)
          contradiction
        · let i := p.placeAt y (.inl ⟨.inl (z, j), hj⟩)
          let k := i.val - A y
          have hk : k < B y := by dsimp [k, i] at *; omega
          let hp := (mem_portList_internal U m B y k).mpr hk
          have he : p.placeAt y (.inr ⟨.inr k, hp⟩) = i :=
            Fin.ext ((placedPort_internal p.hm A B p.fits p.second y _ hp).trans
              (Nat.add_sub_of_le (Nat.le_of_not_gt hA)))
          have hh := p.placeAt_inj y he
          contradiction
      simp [activeMicro, activeColour, colouredAt, microLabel, eraseColour, hnot]
    · have hj' := (mem_portList_internal U n A y j).mp hj
      have hh : (p.placeAt y (.inl ⟨.inr j, hj⟩)).val = j :=
        (placedPort_internal p.hn 0 A p.fitsFirst p.first y _ hj).trans (zero_add _)
      have hlt : j < A y + B y := by omega
      simp [activeMicro, activeColour, colouredAt, microLabel, eraseColour, hh, hlt]
  · obtain ⟨⟨z, j⟩ | j, hj⟩ := b
    · have hnot : ¬ (p.placeAt y (.inr ⟨.inl (z, j), hj⟩)).val < A y + B y := by
        intro h
        by_cases hA : (p.placeAt y (.inr ⟨.inl (z, j), hj⟩)).val < A y
        · let i := p.placeAt y (.inr ⟨.inl (z, j), hj⟩)
          let hp := (mem_portList_internal U n A y i.val).mpr hA
          have he : p.placeAt y (.inl ⟨.inr i.val, hp⟩) = i :=
            Fin.ext ((placedPort_internal p.hn 0 A p.fitsFirst p.first y _ hp).trans (zero_add _))
          have hh := p.placeAt_inj y he
          contradiction
        · let i := p.placeAt y (.inr ⟨.inl (z, j), hj⟩)
          let k := i.val - A y
          have hk : k < B y := by dsimp [k, i] at *; omega
          let hp := (mem_portList_internal U m B y k).mpr hk
          have he : p.placeAt y (.inr ⟨.inr k, hp⟩) = i :=
            Fin.ext ((placedPort_internal p.hm A B p.fits p.second y _ hp).trans
              (Nat.add_sub_of_le (Nat.le_of_not_gt hA)))
          have hh := p.placeAt_inj y he
          have hval : (Sum.inr k : Port V) = .inl (z, j) :=
            congrArg (fun a : {a // a ∈ portList U m B y} => a.val) (Sum.inr.inj hh)
          contradiction
      simp [activeMicro, activeColour, colouredAt, microLabel, eraseColour, hnot]
    · have hj' := (mem_portList_internal U m B y j).mp hj
      have hh : (p.placeAt y (.inr ⟨.inr j, hj⟩)).val = A y + j :=
        placedPort_internal p.hm A B p.fits p.second y _ hj
      have hlt : A y + j < A y + B y := by omega
      simp [activeMicro, activeColour, colouredAt, microLabel, eraseColour, hh, hlt]

private noncomputable def indexAt (x : U)
    (v : PortAt (n := n) (m := m) (A := A) (B := B) x) :
    Fin (portList U n A x).length ⊕ Fin (portList U m B x).length :=
  (Equiv.sumCongr (portEquiv U n A x) (portEquiv U m B x)).symm v

private theorem marking_indexAt (x : U)
    (v : PortAt (n := n) (m := m) (A := A) (B := B) x) :
    p.marking x (indexAt x v) = p.placeAt x v := by
  unfold marking indexAt
  change p.placeAt x ((Equiv.sumCongr (portEquiv U n A x) (portEquiv U m B x))
    ((Equiv.sumCongr (portEquiv U n A x) (portEquiv U m B x)).symm v)) = _
  rw [Equiv.apply_symm_apply]

private theorem labelTanglings_at (r s : U → Current (Fin N)) (x : U)
    (a b : PortAt (n := n) (m := m) (A := A) (B := B) x) :
    (labelTanglings U n m A B (p.partitions r s)).2 x (colouredAt x a) (colouredAt x b) =
      p.partitions r s x (indexAt x a) (indexAt x b) := by
  classical
  unfold labelTanglings
  dsimp only
  rw [dite_eq_left x.property]
  cases a <;> cases b <;> rename_i a b <;>
    simp [colouredAt, indexAt, portEquiv, List.Nodup.getEquiv, List.idxOf_lt_length_iff,
      a.property, b.property] <;> congr!

private def multiplicity (c : Bool) : Current (Option V) := if c then m else n

include p in
private theorem supported (c : Bool) : Supported U ghost (multiplicity (n := n) (m := m) c) := by
  cases c
  · exact p.hn
  · exact p.hm

private def words (c : Bool) : Words N (multiplicity (n := n) (m := m) c) :=
  match c with
  | false => p.first
  | true => p.second

omit [Encodable V] in
private theorem eq_other {x y : Option V} {e : Edge (Option V)} (hx : x ∈ e) (h : e = s(x, y)) :
    Sym2.Mem.other hx = y := by
  rcases Sym2.eq_iff.mp ((Sym2.other_spec hx).trans h) with h | h
  · exact h.2
  · exact h.2.trans h.1

private theorem activeColour_copy (c : Bool) (e : (multiplicity (n := n) (m := m) c).support)
    (j : Fin ((multiplicity (n := n) (m := m) c) e.val))
    (v : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost))
    (hv : p.activeMicro v ∈ (p.words c e j).val) {x y : Option V}
    (hx : blockSite (p.activeMicro v) = x) (he : e.val = s(x, y)) :
    activeColour v = x.map (fun x => (x, c, .inl (y, j.val))) := by
  obtain ⟨_ | ⟨z, a⟩, h⟩ := v
  · obtain rfl : x = none := hx.symm
    rfl
  · obtain rfl : x = some z.val := hx.symm
    cases c with
    | false =>
      obtain ⟨hz, hsite⟩ := incident_copy_index p.hn p.first z.val e j _ hv
      obtain ⟨hp, hp'⟩ := placement_of_incident_copy p.hn 0 A p.fitsFirst p.first z e j hz
      have hh : Sum.inl ⟨.inl (Sym2.Mem.other hz, j.val), hp⟩ = a :=
        p.placeAt_inj z (hp'.trans hsite)
      change some (z.val, colouredAt z a) = _
      rw [← hh]
      simp only [colouredAt, Sum.elim_inl, Option.map_some, eq_other hz he]
    | true =>
      obtain ⟨hz, hsite⟩ := incident_copy_index p.hm p.second z.val e j _ hv
      obtain ⟨hp, hp'⟩ := placement_of_incident_copy p.hm A B p.fits p.second z e j hz
      have hh : Sum.inr ⟨.inl (Sym2.Mem.other hz, j.val), hp⟩ = a :=
        p.placeAt_inj z (hp'.trans hsite)
      change some (z.val, colouredAt z a) = _
      rw [← hh]
      simp only [colouredAt, Sum.elim_inr, Option.map_some, eq_other hz he]

private theorem activeMicro_copy (c : Bool) (e : (multiplicity (n := n) (m := m) c).support)
    (j : Fin ((multiplicity (n := n) (m := m) c) e.val))
    (v : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost))
    {x y : Option V} (he : e.val = s(x, y))
    (hv : activeColour v = x.map (fun x => (x, c, .inl (y, j.val)))) :
    p.activeMicro v ∈ (p.words c e j).val := by
  classical
  by_cases hx : x = none
  · subst x
    have hm : none ∈ e.val := he.symm ▸ Sym2.mem_mk_left _ _
    rw [← (p.words c e j).property, Sym2.mem_map] at hm
    obtain ⟨a, ha, hnone⟩ := hm
    have h₁ : a = none := by cases a <;> simp_all [blockSite]
    subst a
    have h₂ : p.activeMicro v = none := by
      obtain ⟨_ | ⟨z, a⟩, h⟩ := v
      · rfl
      · contradiction
    rw [h₂]
    exact ha
  · obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp hx
    have hmem : some x ∈ e.val := he.symm ▸ Sym2.mem_mk_left _ _
    let z : U := ⟨x, (p.supported c e.val e.property).2 _ hmem⟩
    cases c with
    | false =>
      obtain ⟨hp, hp'⟩ := placement_of_incident_copy p.hn 0 A p.fitsFirst p.first z e j hmem
      let v' : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost) :=
        ⟨some ⟨z, .inl ⟨_, hp⟩⟩, by simp⟩
      have ha : activeColour v' = activeColour v := by
        rw [hv]
        simp only [activeColour, colouredAt, v', z, Option.map_some,
          Sum.elim_inl, eq_other hmem he]
      rw [← activeColour_inj ha]
      change some (z.val, placedPort p.hn 0 A p.fitsFirst p.first z ⟨_, hp⟩) ∈ _
      rw [hp']
      exact (fiberEquiv_mem (p.hn e.val e.property).1 (p.first e j)
        ⟨some x, hmem⟩ _).mpr rfl
    | true =>
      obtain ⟨hp, hp'⟩ := placement_of_incident_copy p.hm A B p.fits p.second z e j hmem
      let v' : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost) :=
        ⟨some ⟨z, .inr ⟨_, hp⟩⟩, by simp⟩
      have ha : activeColour v' = activeColour v := by
        rw [hv]
        simp only [activeColour, colouredAt, v', z, Option.map_some,
          Sum.elim_inr, eq_other hmem he]
      rw [← activeColour_inj ha]
      change some (z.val, placedPort p.hm A B p.fits p.second z ⟨_, hp⟩) ∈ _
      rw [hp']
      exact (fiberEquiv_mem (p.hm e.val e.property).1 (p.second e j)
        ⟨some x, hmem⟩ _).mpr rfl

private def macroBond (a b : TangledVertex V (ColouredPort V)) : Prop :=
  ∃ (c : Bool) (i : ℕ) (x y : Option V), x ≠ y ∧
    a = x.map (fun x => (x, c, .inl (y, i))) ∧ b = y.map (fun y => (y, c, .inl (x, i))) ∧
    i < multiplicity (n := n) (m := m) c s(x, y)

private theorem exterior_iff_macroBond (r s : U → Current (Fin N))
    (a b : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) :
    microExterior (p.total r s) (p.activeMicro a) (p.activeMicro b) ↔
      macroBond (n := n) (m := m) (activeColour a) (activeColour b) := by
  constructor
  · intro h
    let x := blockSite (p.activeMicro a)
    let y := blockSite (p.activeMicro b)
    have aux (c : Bool) (e : (multiplicity (n := n) (m := m) c).support)
        (j : Fin ((multiplicity (n := n) (m := m) c) e.val))
        (he : (p.words c e j).val = s(p.activeMicro a, p.activeMicro b)) :
        macroBond (n := n) (m := m) (activeColour a) (activeColour b) := by
      have hproj : e.val = s(x, y) :=
        (p.words c e j).property.symm.trans (congrArg (Sym2.map blockSite) he)
      exact ⟨c, j.val, x, y, h.1,
        p.activeColour_copy c e j a (he.symm ▸ Sym2.mem_mk_left _ _) rfl hproj,
        p.activeColour_copy c e j b (he.symm ▸ Sym2.mem_mk_right _ _) rfl
          (hproj.trans Sym2.eq_swap), hproj ▸ j.isLt⟩
    rcases (p.exterior_iff_copy r s _ _ h.1).mp h with ⟨e, j, he⟩ | ⟨e, j, he⟩
    · exact aux false e j he
    · exact aux true e j he
  · rintro ⟨c, i, x, y, hxy, ha, hb, hi⟩
    let f := multiplicity (n := n) (m := m) c
    let e : f.support := ⟨s(x, y), Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hi))⟩
    let j : Fin (f e.val) := ⟨i, hi⟩
    have hu := p.activeMicro_copy c e j a rfl ha
    have hv := p.activeMicro_copy c e j b Sym2.eq_swap hb
    have hx : blockSite (p.activeMicro a) = x := by rw [active_site, ha]; cases x <;> rfl
    have hy : blockSite (p.activeMicro b) = y := by rw [active_site, hb]; cases y <;> rfl
    have hsite : blockSite (p.activeMicro a) ≠ blockSite (p.activeMicro b) := hx ▸ hy ▸ hxy
    have hn : p.activeMicro a ≠ p.activeMicro b := fun he => hsite (congrArg blockSite he)
    have he : (p.words c e j).val = s(p.activeMicro a, p.activeMicro b) :=
      Sym2.eq_of_ne_mem hn hu hv (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    apply (p.exterior_iff_copy r s _ _ hsite).mpr
    cases c
    · exact Or.inl ⟨e, j, he⟩
    · exact Or.inr ⟨e, j, he⟩

private def ghostBond (x : V) (p : ColouredPort V) : Prop :=
  match p with
  | (c, .inl (none, i)) => i < multiplicity (n := n) (m := m) c s(some x, none)
  | _ => False

private def rawBond (a b : TangledVertex V (ColouredPort V)) : Prop :=
  match a, b with
  | none, none => False
  | some (x, p), none | none, some (x, p) => ghostBond (n := n) (m := m) x p
  | some (x, p), some (y, q) =>
      ∃ (c : Bool) (i : ℕ), x ≠ y ∧ p = (c, .inl (some y, i)) ∧ q = (c, .inl (some x, i)) ∧
        i < multiplicity (n := n) (m := m) c s(some x, some y)

omit [Encodable V] in
private theorem macroBond_iff_rawBond (a b : TangledVertex V (ColouredPort V)) :
    macroBond (n := n) (m := m) a b ↔ rawBond (n := n) (m := m) a b := by
  constructor
  · rintro ⟨c, i, x, y, hxy, rfl, rfl, hi⟩
    cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some y =>
        change i < multiplicity c s(some y, none)
        rwa [Sym2.eq_swap]
    | some x =>
      cases y with
      | none => exact hi
      | some y => exact ⟨c, i, fun h => hxy (congrArg some h), rfl, rfl, hi⟩
  · cases a with
    | none =>
      cases b with
      | none => exact False.elim
      | some b =>
        obtain ⟨y, d, b⟩ := b
        cases b with
        | inr i => exact False.elim
        | inl v =>
          obtain ⟨_ | z, i⟩ := v
          · exact fun h => ⟨d, i, none, some y, by simp, rfl, rfl,
              by rw [Sym2.eq_swap]; exact h⟩
          · exact False.elim
    | some a =>
      obtain ⟨x, c, a⟩ := a
      cases b with
      | none =>
        cases a with
        | inr i => exact False.elim
        | inl v =>
          obtain ⟨_ | y, i⟩ := v
          · exact fun h => ⟨c, i, some x, none, by simp, rfl, rfl, h⟩
          · exact False.elim
      | some b =>
        obtain ⟨y, d, b⟩ := b
        rintro ⟨e, i, hxy, ha, hb, hi⟩
        exact ⟨e, i, some x, some y, fun h => hxy (Option.some.inj h),
          congrArg (fun z => some (x, z)) ha, congrArg (fun z => some (y, z)) hb, hi⟩

private def rawClique (q : TangledPair V) (a b : TangledVertex V (ColouredPort V)) : Prop :=
  match a, b with
  | some (x, i), some (y, j) => x = y ∧ i ≠ j ∧ q.2 x i j = true
  | _, _ => False

private theorem local_path_site {r s : U → Current (Fin N)} {u v : Option (V × Fin N)}
    (h : ReflTransGen (microInterior (p.total r s)) u v) : blockSite u = blockSite v := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans hab.1

private theorem clique_iff (r s : U → Current (Fin N))
    (a b : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) :
    rawClique (labelTanglings U n m A B (p.partitions r s)) (activeColour a) (activeColour b) ↔
      p.activeMicro a ≠ p.activeMicro b ∧
        ReflTransGen (microInterior (p.total r s)) (p.activeMicro a) (p.activeMicro b) := by
  obtain ⟨_ | ⟨x, i⟩, ha⟩ := a <;> obtain ⟨_ | ⟨y, j⟩, hb⟩ := b
  · exact ⟨False.elim, fun h => h.1 rfl⟩
  · exact ⟨False.elim, fun h => by have he := p.local_path_site h.2; contradiction⟩
  · exact ⟨False.elim, fun h => by have he := p.local_path_site h.2; contradiction⟩
  · constructor
    · rintro ⟨hxy, hne, h⟩
      have hh : x = y := Subtype.ext hxy
      subst y
      change (labelTanglings U n m A B (p.partitions r s)).2 x (colouredAt x i) (colouredAt x j) = true at h
      rw [p.labelTanglings_at r s x i j] at h
      simp only [partitions, placedAtom, decide_eq_true_eq, p.marking_indexAt] at h
      refine ⟨fun h => hne (congrArg (colouredAt x) (p.placeAt_inj x (Prod.mk.inj (Option.some.inj h)).2)), ?_⟩
      exact (p.local_connected_iff r s x _ _).mpr h
    · rintro ⟨hne, h⟩
      have hxy : x = y := Subtype.ext (Option.some.inj (p.local_path_site h))
      subst y
      refine ⟨rfl, fun h => hne (congrArg (fun a => some (x.val, p.placeAt x a)) (colouredAt_inj x h)), ?_⟩
      change (labelTanglings U n m A B (p.partitions r s)).2 x (colouredAt x i) (colouredAt x j) = true
      rw [p.labelTanglings_at r s x i j]
      simp only [partitions, placedAtom, decide_eq_true_eq, p.marking_indexAt]
      exact (p.local_connected_iff r s x _ _).mp h

omit [Encodable V] in
private theorem multiplicity_apply (c : Bool) (e : Edge (Option V)) :
    multiplicity (n := n) (m := m) c e = (if c then (m : Edge (Option V) → ℕ) else n) e := by
  cases c <;> rfl

private theorem colour_adj_raw (r s : U → Current (Fin N))
    (u v : (tangledGraph U ghost (labelTanglings U n m A B (p.partitions r s)) A B).vertices) :
    let q := labelTanglings U n m A B (p.partitions r s)
    (tangledGraph U ghost q A B).graph.Adj u v ↔ u ≠ v ∧
      ((rawClique q u.val v.val ∨ rawBond (n := n) (m := m) u.val v.val) ∨
       (rawClique q v.val u.val ∨ rawBond (n := n) (m := m) v.val u.val)) := by
  have hq : (labelTanglings U n m A B (p.partitions r s)).1 = ((n : Edge (Option V) → ℕ), (m : Edge (Option V) → ℕ)) := rfl
  dsimp only [tangledGraph, SimpleGraph.fromRel_adj]
  apply and_congr_right
  intro _
  obtain ⟨u | ⟨x, c, a⟩, hu⟩ := u <;> obtain ⟨v | ⟨y, d, b⟩, hv⟩ := v
  · simp [rawClique, rawBond]
  · cases b with
    | inr i => simp [rawClique, rawBond, ghostBond]
    | inl z => obtain ⟨_ | y, i⟩ := z <;> simp [rawClique, rawBond, ghostBond, multiplicity_apply, hq]
  · cases a with
    | inr i => simp [rawClique, rawBond, ghostBond]
    | inl z => obtain ⟨_ | y, i⟩ := z <;> simp [rawClique, rawBond, ghostBond, multiplicity_apply, hq]
  · simp [rawClique, rawBond, multiplicity_apply, hq]

private theorem active_adj (r s : U → Current (Fin N))
    (a b : Active (U := U) (n := n) (m := m) (A := A) (B := B) (ghost := ghost)) :
    let G := tangledGraph U ghost (labelTanglings U n m A B (p.partitions r s)) A B
    G.graph.Adj ⟨activeColour a, p.activeColour_live r s a⟩ ⟨activeColour b, p.activeColour_live r s b⟩ ↔
      (p.activeMicro a ≠ p.activeMicro b ∧
        ReflTransGen (microInterior (p.total r s)) (p.activeMicro a) (p.activeMicro b)) ∨
          microExterior (p.total r s) (p.activeMicro a) (p.activeMicro b) := by
  dsimp only
  have hrew := p.colour_adj_raw r s ⟨activeColour a, p.activeColour_live r s a⟩
    ⟨activeColour b, p.activeColour_live r s b⟩
  dsimp only at hrew
  rw [hrew]
  simp only [← macroBond_iff_rawBond, p.clique_iff]
  rw [← p.exterior_iff_macroBond r s a b, ← p.exterior_iff_macroBond r s b a]
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl ⟨h.1.symm, interior_connected_symm h.2⟩
    · exact Or.inr (exterior_symm h)
  · intro h
    have hne : p.activeMicro a ≠ p.activeMicro b :=
      h.elim And.left (fun h he => h.1 (congrArg blockSite he))
    exact ⟨fun h => hne (congrArg p.activeMicro (activeColour_inj (congrArg Subtype.val h))), Or.inl h⟩

/-- At a collision-free placement the tested graph is exactly the port graph
of its block partitions, up to external relabeling. -/
public theorem test_partitions (r s : U → Current (Fin N))
    (F : TangledGraph V (Port V) → ℝ≥0∞) (hF : IsGraphTest F) :
    F (uncolouredGraph U ghost (labelTanglings U n m A B (p.partitions r s)) A B) =
      F (microReader U ghost (A + B) (p.total r s)) := by
  let G := tangledGraph U ghost (labelTanglings U n m A B (p.partitions r s)) A B
  let e : Active U ghost n m A B ≃ G.vertices := Equiv.ofBijective
    (fun a => ⟨activeColour a, p.activeColour_live r s a⟩)
    ⟨fun a b h => activeColour_inj (congrArg Subtype.val h),
      fun u => by
        obtain ⟨a, ha⟩ := p.activeColour_surj r s u
        exact ⟨a, Subtype.ext ha⟩⟩
  let f : Active U ghost n m A B ≃ keptPoints U ghost (A + B) (p.total r s) := Equiv.ofBijective
    (fun a => ⟨p.activeMicro a, p.activeMicro_live r s a⟩)
    ⟨fun _ _ h => p.activeMicro_inj (congrArg Subtype.val h),
      fun u => by
        obtain ⟨a, ha⟩ := p.activeMicro_surj r s u
        exact ⟨a, Subtype.ext ha⟩⟩
  refine graphTest_microReader U ghost A B (p.total r s) _ F hF (e.symm.trans f) ?_ ?_ ?_
  · intro u
    obtain ⟨a, rfl⟩ := e.surjective u
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact p.active_site a
  · intro u x i
    obtain ⟨a, rfl⟩ := e.surjective u
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact p.active_internal a x i
  · intro u v
    obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact p.active_adj r s a b

end DisjointWords

end Phi44.Proofs.GPPS.Switch
