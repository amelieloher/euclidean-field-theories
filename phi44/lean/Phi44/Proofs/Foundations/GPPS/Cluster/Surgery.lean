module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Exterior
public import Phi44.Proofs.Foundations.GPPS.Cluster.Modification
public import Phi44.Proofs.Foundations.GPPS.Cluster.Events

/-! # Connectivity under complete tangling insertion -/

open Set Relation

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

private theorem latticePort_active_iff {q : ClusterPair} (hq : HasLatticeSupport q)
    (x : Site) (p : ColouredPort Site) : latticePort q x p ↔ IsActivePort q x p := by
  constructor
  · rcases p with ⟨c, (⟨(_ | y), i⟩ | i)⟩
    · exact False.elim
    · intro h
      exact ⟨trivial, trivial, fun he => ne_of_mem_latticeNeighbours h.1 (Option.some.inj he).symm, h.2⟩
    · exact False.elim
  · intro hp
    obtain ⟨y, i, hy, he, hi⟩ := active_port_copy hq hp
    obtain ⟨c, p⟩ := p
    change p = .inl (some y, i) at he
    subst p
    exact ⟨hy, hi⟩

private theorem insertion_support {q : ClusterPair} (hq : HasLatticeSupport q)
    (S : Finset Site) (n m : Current (Option Site)) :
    HasLatticeSupport (completeInsertion S (vacantBonds S n m) q) := by
  classical
  intro e he
  by_cases hf : e ∈ vacantBonds S n m
  · obtain ⟨⟨x, k, _, _, h⟩, _⟩ := mem_vacantBonds.mp hf
    exact ⟨x, k, h⟩
  · apply hq
    simpa only [completeInsertion, doubleBonds_notMem hf, add_zero] using he

private theorem active_of_insertion {q : ClusterPair} {S : Finset Site}
    {F : Finset (Edge (Option Site))} {x : Site} {p : ColouredPort Site}
    (hp : IsActivePort q x p) : IsActivePort (completeInsertion S F q) x p := by
  rcases p with ⟨c, (⟨y, i⟩ | i)⟩
  · refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
    cases c
    · exact hp.2.2.2.trans_le (Nat.le_add_right _ _)
    · exact hp.2.2.2
  · exact hp

private theorem endpoint_outside {S : Finset Site} {n m : Current (Option Site)}
    {x : Site} (hx : x ∉ S) (y : Option Site) :
    s(some x, y) ∉ vacantBonds S n m := by
  intro h
  obtain ⟨⟨z, k, hz, hz', h⟩, _⟩ := mem_vacantBonds.mp h
  rcases Sym2.eq_iff.mp h with ⟨he, _⟩ | ⟨he, _⟩
  · exact hx (Option.some.inj he ▸ hz)
  · exact hx (Option.some.inj he ▸ hz')

private theorem insertion_active_outside {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} {x : Site} (hx : x ∉ S) (p : ColouredPort Site) :
    IsActivePort (completeInsertion S (vacantBonds S n m) q) x p ↔ IsActivePort q x p := by
  refine ⟨?_, active_of_insertion⟩
  rcases p with ⟨c, (⟨y, i⟩ | i)⟩
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    have hzero := doubleBonds_notMem (endpoint_outside (n := n) (m := m) hx y)
    cases c
    · have h' : i < q.1.1 s(some x, y) + doubleBonds (vacantBonds S n m) s(some x, y) := h.2.2.2
      rwa [hzero, add_zero] at h'
    · exact h.2.2.2
  · exact id

private theorem insertion_complete_at {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} (hq : HasLatticeSupport q)
    {x : Site} (hx : x ∈ S) {p r : ColouredPort Site}
    (hp : IsActivePort (completeInsertion S (vacantBonds S n m) q) x p)
    (hr : IsActivePort (completeInsertion S (vacantBonds S n m) q) x r) :
    (completeInsertion S (vacantBonds S n m) q).2 x p r = true := by
  classical
  simp only [completeInsertion, hx, ite_true, decide_eq_true_eq]
  have hsup := insertion_support hq S n m
  exact ⟨(latticePort_active_iff hsup x p).mpr hp, (latticePort_active_iff hsup x r).mpr hr⟩

private theorem insertion_portLink {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} (hq : HasLatticeSupport q)
    {x y : Site} {p r : ColouredPort Site} (hp : IsActivePort q x p) (hr : IsActivePort q y r)
    (h : portLink q x p y r) : portLink (completeInsertion S (vacantBonds S n m) q) x p y r := by
  classical
  rcases h with ⟨rfl, hpq, hpr⟩ | ⟨c, i, hxy, rfl, rfl, hi⟩
  · refine Or.inl ⟨rfl, hpq, ?_⟩
    by_cases hx : x ∈ S
    · exact insertion_complete_at hq hx (active_of_insertion hp) (active_of_insertion hr)
    · simpa only [completeInsertion, hx, ite_false] using hpr
  · refine Or.inr ⟨c, i, hxy, rfl, rfl, ?_⟩
    cases c
    · exact hi.trans_le (Nat.le_add_right _ _)
    · exact hi

private theorem insertion_adj {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} (hq : HasLatticeSupport q)
    {u v : ClusterVertex} (h : ClusterAdj q u v) :
    ClusterAdj (completeInsertion S (vacantBonds S n m) q) u v := by
  obtain ⟨x, p, rfl⟩ := cluster_vertex_some h.1
  obtain ⟨y, r, rfl⟩ := cluster_vertex_some h.2.1
  obtain ⟨hp, hr, h⟩ := cluster_adj_iff.mp h
  exact cluster_adj_iff.mpr ⟨active_of_insertion hp, active_of_insertion hr,
    h.imp (insertion_portLink hq hp hr) (insertion_portLink hq hr hp)⟩

private theorem insertion_connected {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} (hq : HasLatticeSupport q)
    {W : Set ClusterVertex} {u v : ClusterVertex} (h : CurrentConnectedIn W q u v) :
    CurrentConnectedIn W (completeInsertion S (vacantBonds S n m) q) u v := by
  exact connectedIn_map id (fun _ hw => hw)
    (fun u _ hu => by
      obtain ⟨x, p, rfl⟩ := cluster_vertex_some hu
      exact active_of_insertion (F := vacantBonds S n m) (show IsActivePort q x p from hu))
    (fun _ _ hu hv h => connectedIn_of_adj (insertion_adj hq h) hu hv) h

private theorem insertion_portLink_outside {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} {x y : Site} (hx : x ∉ S) (p r : ColouredPort Site) :
    portLink (completeInsertion S (vacantBonds S n m) q) x p y r ↔ portLink q x p y r := by
  classical
  simp only [portLink, completeInsertion, hx, ite_false]
  refine or_congr Iff.rfl (exists_congr fun c => exists_congr fun i => ?_)
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    doubleBonds_notMem (endpoint_outside (n := n) (m := m) hx (some y)), add_zero]

private theorem insertion_exterior {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} (hq : HasLatticeSupport q) {u v : ClusterVertex} :
    CurrentConnectedIn (siteLift (↑S : Set Site))ᶜ (completeInsertion S (vacantBonds S n m) q) u v ↔
      CurrentConnectedIn (siteLift (↑S : Set Site))ᶜ q u v := by
  refine ⟨?_, insertion_connected hq⟩
  apply connectedIn_map id (fun _ h => h)
  · intro u hw hu
    obtain ⟨x, p, rfl⟩ := cluster_vertex_some hu
    exact (insertion_active_outside (n := n) (m := m) (show x ∉ S from hw) p).mp hu
  · intro u v hu hv h
    obtain ⟨x, p, rfl⟩ := cluster_vertex_some h.1
    obtain ⟨y, r, rfl⟩ := cluster_vertex_some h.2.1
    have hx : x ∉ S := hu
    have hy : y ∉ S := hv
    obtain ⟨hp, hr, he⟩ := cluster_adj_iff.mp h
    apply connectedIn_of_adj _ hu hv
    exact cluster_adj_iff.mpr ⟨(insertion_active_outside hx _).mp hp,
      (insertion_active_outside hy _).mp hr,
      he.imp (insertion_portLink_outside hx _ _).mp (insertion_portLink_outside hy _ _).mp⟩

private theorem insertion_infinite_exterior {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} (hq : HasLatticeSupport q) (u : ClusterVertex) :
    infiniteIn (siteLift (↑S : Set Site))ᶜ (completeInsertion S (vacantBonds S n m) q) u ↔
      infiniteIn (siteLift (↑S : Set Site))ᶜ q u := by
  apply Iff.of_eq
  apply congrArg Set.Infinite
  ext v
  exact insertion_exterior hq

/-- Connectivity of a set of lattice sites via nearest-neighbour bonds
with both endpoints in the set. -/
@[expose] public def latticeConnected (S : Finset Site) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ latticeNeighbours a) x y

private theorem positive_inserted_bond {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)}
    (h : q.1 ∈ bareAtom (incidentBonds S) n m) {x : Site} {k : Fin 4}
    (hx : x ∈ S) (hy : x + unitVec k ∈ S) :
    ∃ c : Bool, 0 <
      (if c then (completeInsertion S (vacantBonds S n m) q).1.2
       else (completeInsertion S (vacantBonds S n m) q).1.1) s(some x, some (x + unitVec k)) := by
  classical
  let e := s(some x, some (x + unitVec k))
  by_cases hq : q.1.1 e = 0 ∧ q.1.2 e = 0
  · have he : e ∈ incidentBonds S := Finset.mem_biUnion.mpr ⟨x, hx,
      Finset.mem_image_of_mem _ ((mem_latticeNeighbours _ _).mpr ⟨k, Or.inl rfl⟩)⟩
    have hv : e ∈ vacantBonds S n m := mem_vacantBonds.mpr
      ⟨⟨x, k, hx, hy, rfl⟩, (h.1 e he).symm.trans hq.1, (h.2 e he).symm.trans hq.2⟩
    refine ⟨false, ?_⟩
    change 0 < q.1.1 e + doubleBonds (vacantBonds S n m) e
    rw [doubleBonds_mem hv]
    omega
  · rcases not_and_or.mp hq with h₁ | h₂
    · exact ⟨false, (Nat.pos_of_ne_zero h₁).trans_le (Nat.le_add_right _ _)⟩
    · exact ⟨true, Nat.pos_of_ne_zero h₂⟩

private theorem inserted_step {q : ClusterPair} {S : Finset Site}
    {n m : Current (Option Site)} (h : q.1 ∈ bareAtom (incidentBonds S) n m)
    {x y : Site} (hx : x ∈ S) (hy : y ∈ S) (hn : y ∈ latticeNeighbours x) :
    ∃ p r, ClusterAdj (completeInsertion S (vacantBonds S n m) q) (some (x, p)) (some (y, r)) := by
  have hxy := ne_of_mem_latticeNeighbours hn
  obtain ⟨k, he | he⟩ := (mem_latticeNeighbours _ _).mp hn
  · subst y
    obtain ⟨c, hc⟩ := positive_inserted_bond h hx hy
    exact ⟨_, _, paired_adj hxy hc⟩
  · have h' : x = y + unitVec k := by rw [he]; abel
    obtain ⟨c, hc⟩ := positive_inserted_bond h (k := k) hy (h' ▸ hx)
    rw [← h'] at hc
    exact ⟨_, _, cluster_adj_symm _ (paired_adj hxy.symm hc)⟩

private theorem insertion_lift_connected {q : ClusterPair} {S : Finset Site}
    (hq : HasLatticeSupport q) (hS : latticeConnected S) {n m : Current (Option Site)}
    (h : q.1 ∈ bareAtom (incidentBonds S) n m) {u v : ClusterVertex}
    (hu : CurrentConnectedIn (siteLift (↑S : Set Site)) (completeInsertion S (vacantBonds S n m) q) u u)
    (hv : CurrentConnectedIn (siteLift (↑S : Set Site)) (completeInsertion S (vacantBonds S n m) q) v v) :
    CurrentConnectedIn (siteLift (↑S : Set Site)) (completeInsertion S (vacantBonds S n m) q) u v := by
  let q' := completeInsertion S (vacantBonds S n m) q
  let W := siteLift (↑S : Set Site)
  have sat (x : Site) (hx : x ∈ S) (p r : ColouredPort Site) (hp : IsActivePort q' x p)
      (hr : IsActivePort q' x r) : CurrentConnectedIn W q' (some (x, p)) (some (x, r)) := by
    by_cases he : p = r
    · subst r
      exact connectedIn_refl hp hx
    · exact connectedIn_of_adj (cluster_adj_iff.mpr
        ⟨hp, hr, Or.inl (Or.inl ⟨rfl, he, insertion_complete_at hq hx hp hr⟩)⟩) hx hx
  obtain ⟨x, p, rfl⟩ := cluster_vertex_some hu.1
  obtain ⟨y, r, rfl⟩ := cluster_vertex_some hv.1
  have hh (p r : ColouredPort Site) (hp : IsActivePort q' x p) (hr : IsActivePort q' y r)
      (hx : x ∈ S) (hy : y ∈ S) : CurrentConnectedIn W q' (some (x, p)) (some (y, r)) := by
    clear hu hv
    have hpath := hS x hx y hy
    revert r hr hy
    induction hpath with
    | refl => exact fun r hr _ => sat x hx p r hp hr
    | @tail a b _ hab ih =>
      intro r hr _
      obtain ⟨pa, pb, hb⟩ := inserted_step h hab.1 hab.2.1 hab.2.2
      exact connectedIn_trans (ih pa hb.1 hab.1)
        (connectedIn_trans (connectedIn_of_adj hb hab.1 hab.2.1) (sat _ hab.2.1 _ _ hb.2.1 hr))
  exact hh p r hu.1 hv.1 hu.2.2.1 hv.2.2.1

/-- Connecting a lift which meets every infinite cluster leaves at most
one infinite cluster. -/
public theorem insertion_atMostOne {q : ClusterPair} {S : Finset Site}
    (hq : HasLatticeSupport q) (hS : latticeConnected S) (hAll : infiniteClustersMeet (siteLift (↑S : Set Site)) q)
    {n m : Current (Option Site)} (h : q.1 ∈ bareAtom (incidentBonds S) n m) :
    AtMostOneInfiniteCluster (completeInsertion S (vacantBonds S n m) q) := by
  let q' := completeInsertion S (vacantBonds S n m) q
  let W := siteLift (↑S : Set Site)
  have hw (u : ClusterVertex) (hu : InInfiniteCluster q' u) :
      ∃ v, InInfiniteCluster q v ∧ CurrentConnected q' u v := by
    rcases infinite_external_branch (insertion_support hq S n m) S hu with hu' | ⟨a, b, _, ha, hab, hb⟩
    · exact ⟨u, infiniteIn_mono ((insertion_infinite_exterior hq u).mp hu') (subset_univ _),
        infiniteIn_connected hu⟩
    · exact ⟨b, infiniteIn_mono ((insertion_infinite_exterior hq b).mp hb) (subset_univ _),
        connectedIn_trans ha (connectedIn_of_adj hab trivial trivial)⟩
  intro u v hu hv
  obtain ⟨u', hu', huq⟩ := hw u hu
  obtain ⟨v', hv', hvq⟩ := hw v hv
  obtain ⟨a, ha, hua⟩ := hAll u' hu'
  obtain ⟨b, hb, hvb⟩ := hAll v' hv'
  have hl := insertion_lift_connected hq hS h
    (insertion_connected hq (connectedIn_refl hua.2.1 ha))
    (insertion_connected hq (connectedIn_refl hvb.2.1 hb))
  exact connectedIn_trans (connectedIn_trans huq (insertion_connected hq hua))
    (connectedIn_trans (connected_of_connectedIn hl)
      (connectedIn_symm (connectedIn_trans hvq (insertion_connected hq hvb))))

/-- Three distinct old infinite clusters hitting a lift give a coarse
trifurcation after the insertion. -/
public theorem insertion_coarse {q : ClusterPair} {S : Finset Site}
    (hq : HasLatticeSupport q) (hS : latticeConnected S)
    (hThree : distinctInfinite (siteLift (↑S : Set Site)) 3 q)
    {n m : Current (Option Site)} (h : q.1 ∈ bareAtom (incidentBonds S) n m) :
    coarseTrifurcation (siteLift (↑S : Set Site)) (completeInsertion S (vacantBonds S n m) q) := by
  let W := siteLift (↑S : Set Site)
  let q' := completeInsertion S (vacantBonds S n m) q
  obtain ⟨u, hu, hd⟩ := hThree
  have hb (i : Fin 3) : ∃ a b, a ∈ W ∧ CurrentConnected q (u i) a ∧ ClusterAdj q a b ∧
      infiniteIn Wᶜ q b := by
    rcases infinite_external_branch hq S (hu i).2 with hc | h'
    · exact False.elim ((infiniteIn_connected hc).2.2.1 (hu i).1)
    · exact h'
  choose a b hab using hb
  have hA (i : Fin 3) : CurrentConnectedIn W q' (a i) (a i) :=
    insertion_connected hq (connectedIn_refl (hab i).2.2.1.1 (hab i).1)
  refine ⟨a 0, hA 0, fun v hv => insertion_lift_connected hq hS h (hA 0) hv, b, ?_, ?_⟩
  · intro i
    refine ⟨(insertion_infinite_exterior hq _).mpr (hab i).2.2.2, ?_⟩
    have hc := insertion_lift_connected hq hS h (hA 0) (hA i)
    exact connectedIn_trans (connectedIn_mono hc (subset_insert _ _))
      (connectedIn_of_adj (insertion_adj hq (hab i).2.2.1)
        (subset_insert _ _ (hab i).1) (mem_insert _ _))
  · intro i j hij h'
    apply hd hij
    have hpath (k : Fin 3) : CurrentConnected q (u k) (b k) :=
      connectedIn_trans (hab k).2.1 (connectedIn_of_adj (hab k).2.2.1 trivial trivial)
    exact connectedIn_trans (hpath i)
      (connectedIn_trans (connected_of_connectedIn ((insertion_exterior hq).mp h'))
        (connectedIn_symm (hpath j)))

end Phi44.Proofs.GPPSCluster
