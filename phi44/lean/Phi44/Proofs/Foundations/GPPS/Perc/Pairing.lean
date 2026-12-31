module

public import Phi44.Proofs.Foundations.GPPS.Perc.Events
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The two selected source labels pair after completing the endpoint blocks -/

open Set Relation
open scoped ENNReal

namespace Phi44.Proofs.GPPSPerc

open Phi44.GPPS Phi44.Proofs.GPPSCluster

/-- The moment with one insertion at each endpoint, counting both if they coincide. -/
@[expose] public noncomputable def pairMoment (x y : Site) : Moment Site := by
  classical
  exact fun z => (if z = x then 1 else 0) + (if z = y then 1 else 0)

private theorem pairMoment_pos {x y z : Site} (hz : z = x ∨ z = y) :
    0 < pairMoment x y z := by
  classical
  rcases hz with rfl | rfl <;> simp [pairMoment]

public theorem pairMoment_zero {x y z : Site} (hx : z ≠ x) (hy : z ≠ y) :
    pairMoment x y z = 0 := by
  classical
  simp [pairMoment, hx, hy]

public theorem pairMoment_sum {U : Finset Site} {x y : Site} (hx : x ∈ U) (hy : y ∈ U) :
    ∑ z ∈ U, pairMoment x y z = 2 := by
  classical
  simp [pairMoment, Finset.sum_add_distrib, hx, hy]

private theorem some_adj_iff {q : ClusterPair} {U : Set Site} {ghost : Bool}
    {A B : Moment Site} {x y : Site} {p r : ColouredPort Site} :
    (tangledGraph U ghost q A B).adj (some (x, p)) (some (y, r)) ↔
      IsGraphVertex U ghost q A B (some (x, p)) ∧
        IsGraphVertex U ghost q A B (some (y, r)) ∧
        (portLink q x p y r ∨ portLink q y r x p) := by
  have hn {a b : Site} {s t : ColouredPort Site} (h : portLink q a s b t) :
      some (a, s) ≠ some (b, t) := by
    intro he
    have hh := Prod.mk.inj (Option.some.inj he)
    rcases h with ⟨_, h, _⟩ | ⟨_, _, h, _⟩
    · exact h hh.2
    · exact h hh.1
  have hadj (hu : IsGraphVertex U ghost q A B (some (x, p)))
      (hv : IsGraphVertex U ghost q A B (some (y, r))) :
      (tangledGraph U ghost q A B).graph.Adj ⟨some (x, p), hu⟩ ⟨some (y, r), hv⟩ ↔
        some (x, p) ≠ some (y, r) ∧ (portLink q x p y r ∨ portLink q y r x p) := by
    have hne :
        ((⟨some (x, p), hu⟩ : {v | IsGraphVertex U ghost q A B v}) ≠
          ⟨some (y, r), hv⟩) ↔ some (x, p) ≠ some (y, r) :=
      not_congr Subtype.ext_iff
    rcases p with ⟨c, (⟨(_ | z), i⟩ | i)⟩ <;>
      rcases r with ⟨d, (⟨(_ | t), j⟩ | j)⟩ <;>
      exact hne.and Iff.rfl
  constructor
  · rintro ⟨hu, hv, h⟩
    exact ⟨hu, hv, ((hadj hu hv).mp h).2⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨hu, hv, (hadj hu hv).mpr ⟨h.elim (fun h => hn h) (fun h => (hn h).symm), h⟩⟩

private theorem erased_adj {q : ClusterPair} {U : Finset Site} {A : Moment Site}
    {u v : ClusterVertex} (h : (tangledGraph U true q A 0).adj u v)
    (hne : eraseColour q.1.1 A u ≠ eraseColour q.1.1 A v) :
    (uncolouredGraph U true q A 0).adj (eraseColour q.1.1 A u) (eraseColour q.1.1 A v) := by
  refine ⟨⟨u, h.1, rfl⟩, ⟨v, h.2.1, rfl⟩, ?_⟩
  exact ⟨fun he => hne (congrArg Subtype.val he), Or.inl ⟨u, v, h, rfl, rfl⟩⟩

private theorem erase_ne {q : ClusterPair} {U : Finset Site} {A : Moment Site}
    {u v : ClusterVertex} (hu : IsGraphVertex U true q A 0 u)
    (hv : IsGraphVertex U true q A 0 v) (hne : u ≠ v) :
    eraseColour q.1.1 A u ≠ eraseColour q.1.1 A v := by
  intro he
  apply hne
  rcases u with _ | ⟨x, c, p⟩ <;> rcases v with _ | ⟨y, d, r⟩
  · rfl
  · contradiction
  · contradiction
  have hs : x = y := congrArg Prod.fst (Option.some.inj he)
  subst y
  have hp := congrArg Prod.snd (Option.some.inj he)
  rcases p with ⟨z, i⟩ | i <;> rcases r with ⟨w, j⟩ | j
  · obtain ⟨rfl, hj⟩ := Prod.mk.inj (Sum.inl.inj hp)
    cases c <;> cases d
    · simp only [Bool.false_eq_true, ite_false, zero_add] at hj
      rw [hj]
    · have hlt : i < q.1.1 s(some x, z) := hu.2.2.2
      simp only [Bool.false_eq_true, ite_false, ite_true, zero_add] at hj
      omega
    · have hlt : j < q.1.1 s(some x, z) := hv.2.2.2
      simp only [Bool.false_eq_true, ite_false, ite_true, zero_add] at hj
      omega
    · simp only [ite_true, Nat.add_right_inj] at hj
      rw [hj]
  · simp only [Sum.inl_ne_inr] at hp
  · simp only [Sum.inr_ne_inl] at hp
  · cases c <;> cases d
    · have hh := Sum.inr.inj hp
      change 0 + i = 0 + j at hh
      rw [zero_add, zero_add] at hh
      rw [hh]
    all_goals first | exact (Nat.not_lt_zero _ hu.2).elim | exact (Nat.not_lt_zero _ hv.2).elim

private theorem pairing_of_path {U : Finset Site} {x y : Site} (hx : x ∈ U) (hy : y ∈ U)
    (hne : x ≠ y) (G : TangledGraph Site (Port Site))
    (h : ReflTransGen (fun a b => a.elim False (fun v => v.1 ∈ U) ∧
      b.elim False (fun v => v.1 ∈ U) ∧ G.adj a b)
      (some (x, .inr 1)) (some (y, .inr 1))) :
    TangledPairing U false (pairMoment x y) (pairMoment x y) G.adj := by
  classical
  let A := pairMoment x y
  let u : TangledVertex Site (Port Site) := some (x, .inr 1)
  let v : TangledVertex Site (Port Site) := some (y, .inr 1)
  let R : TangledVertex Site (Port Site) → TangledVertex Site (Port Site) → Prop :=
    fun a b => a.elim False (fun w => w.1 ∈ U) ∧ b.elim False (fun w => w.1 ∈ U) ∧ G.adj a b
  let marks : Finset (TangledVertex Site (Port Site)) := U.biUnion fun z => (Finset.range (A z)).image fun i => some (z, Sum.inr (A z + i))
  have hm : marks = {u, v} := by
    ext a
    simp only [marks, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨z, _, i, hi, rfl⟩
      by_cases hzx : z = x
      · subst z
        have ha : A x = 1 := by simp [A, pairMoment, hne]
        have h0 : i = 0 := by omega
        simp [u, ha, h0]
      · by_cases hzy : z = y
        · subst z
          have ha : A y = 1 := by simp [A, pairMoment, hne.symm]
          have h0 : i = 0 := by omega
          simp [v, ha, h0]
        · change i < pairMoment x y z at hi
          rw [pairMoment_zero hzx hzy] at hi
          exact (Nat.not_lt_zero _ hi).elim
    · rintro (rfl | rfl)
      · exact ⟨x, hx, 0, by simp [A, pairMoment, hne], by simp [u, A, pairMoment, hne]⟩
      · exact ⟨y, hy, 0, by simp [A, pairMoment, hne.symm], by simp [v, A, pairMoment, hne.symm]⟩
  have huv : u ≠ v := fun he => hne (congrArg Prod.fst (Option.some.inj he))
  have _ : Std.Symm R := ⟨fun _ _ h' =>
    ⟨h'.2.1, h'.1, ⟨h'.2.2.2.1, h'.2.2.1, h'.2.2.2.2.symm⟩⟩⟩
  have hfilter (a : TangledVertex Site (Port Site)) (ha : a ∈ marks) :
      marks.filter (fun b => ReflTransGen R a b) = marks := by
    rw [hm]
    rw [hm, Finset.mem_insert, Finset.mem_singleton] at ha
    apply Finset.filter_eq_self.mpr
    intro b hb
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .refl
    · exact h
    · exact symm (show ReflTransGen R u v from h)
    · exact .refl
  have hcard : Even marks.card := by
    rw [hm, Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using huv),
      Finset.card_singleton]
    decide
  unfold TangledPairing
  simp only [Bool.false_eq_true, false_and, ite_false, Finset.union_empty]
  intro a ha
  have ha' : a ∈ marks := by
    simpa only [marks, A, Finset.mem_biUnion, Finset.mem_image] using ha
  have he := hfilter a ha'
  have he' : Even (marks.filter (fun b => ReflTransGen R a b)).card := he.symm ▸ hcard
  convert he' using 2
  ext b
  simp only [Finset.mem_filter, marks, A, R, Finset.mem_biUnion, Finset.mem_image]

/-- Every path in the sourceless event is preserved by adding the complete
endpoint blocks, and the two final internal labels then satisfy pairing. -/
public theorem pairing_of_completion {U S : Finset Site} (hS : S ⊆ U)
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) {q w : ClusterPair}
    (hc : w.1 = q.1)
    (hsub : ∀ z p r, q.2 z p r = true →
      IsGraphVertex U true w (pairMoment x y + pairMoment x y) 0 (some (z, p)) →
      IsGraphVertex U true w (pairMoment x y + pairMoment x y) 0 (some (z, r)) →
      w.2 z p r = true)
    (hfull : ∀ z, z = x ∨ z = y → ∀ p r,
      IsGraphVertex U true w (pairMoment x y + pairMoment x y) 0 (some (z, p)) →
      IsGraphVertex U true w (pairMoment x y + pairMoment x y) 0 (some (z, r)) →
      w.2 z p r = true)
    (hq : q ∈ connectionIn S x y) :
    TangledPairing U false (pairMoment x y) (pairMoment x y)
      (uncolouredGraph U true w (pairMoment x y + pairMoment x y) 0).adj := by
  let A := pairMoment x y
  let C := A + A
  let G := tangledGraph U true w C 0
  let H := uncolouredGraph U true w C 0
  let f := eraseColour w.1.1 C
  let core := fun a : TangledVertex Site (Port Site) => a.elim False (fun v => v.1 ∈ U)
  let R := fun a b => core a ∧ core b ∧ H.adj a b
  have fact (u : ClusterVertex) (hu : u ∈ internalPorts S) : core (f u) := by
    obtain ⟨a, ha, _, _, _, _, rfl⟩ := internalPorts_form hu
    exact hS ha
  have hv (u : ClusterVertex) (hu : u ∈ internalPorts S) (hu' : u ∈ (clusterGraph q).vertices) :
      u ∈ G.vertices := by
    obtain ⟨a, ha, z, hz, c, i, rfl⟩ := internalPorts_form hu
    change IsGraphVertex U true w C 0 (some (a, (c, .inl (some z, i))))
    change _ ∧ _ ∧ _ ∧ _ at hu'
    exact ⟨hS ha, hS hz, hu'.2.2.1, by rw [hc]; exact hu'.2.2.2⟩
  have step (u v : ClusterVertex) (hu : u ∈ internalPorts S) (hv' : v ∈ internalPorts S)
      (h : ClusterAdj q u v) : R (f u) (f v) := by
    refine ⟨fact u hu, fact v hv', ?_⟩
    have huG := hv u hu h.1
    have hvG := hv v hv' h.2.1
    have hne' := erase_ne huG hvG (fun he => cluster_adj_irrefl q u (he ▸ h))
    apply erased_adj _ hne'
    obtain ⟨a, _, _, _, _, _, rfl⟩ := internalPorts_form hu
    obtain ⟨b, _, _, _, _, _, rfl⟩ := internalPorts_form hv'
    have lift {a b : Site} {p r : ColouredPort Site}
        (ha : IsGraphVertex U true w C 0 (some (a, p))) (hb : IsGraphVertex U true w C 0 (some (b, r)))
        (h : portLink q a p b r) : portLink w a p b r := by
      rcases h with ⟨rfl, hp, hτ⟩ | ⟨c, i, hab, rfl, rfl, hi⟩
      · exact Or.inl ⟨rfl, hp, hsub _ _ _ hτ ha hb⟩
      · exact Or.inr ⟨c, i, hab, rfl, rfl, by rw [hc]; exact hi⟩
    exact some_adj_iff.mpr ⟨huG, hvG, (cluster_adj_iff.mp h).2.2.imp (lift huG hvG) (lift hvG huG)⟩
  obtain ⟨p, r, h⟩ := hq
  have path : ReflTransGen R (f (some (x, p))) (f (some (y, r))) :=
    ReflTransGen.lift f (fun a b hh => step a b hh.1 hh.2.1 hh.2.2) _ _ h.2.2.2.2
  have join (z : Site) (hz : z ∈ U) (hz' : z = x ∨ z = y) (p : ColouredPort Site)
      (hp : some (z, p) ∈ G.vertices) (hint : p.2 ≠ .inr 1) :
      R (some (z, .inr 1)) (f (some (z, p))) := by
    let u : ClusterVertex := some (z, (false, .inr 1))
    have hu : u ∈ G.vertices := ⟨hz, by
      have hh := pairMoment_pos hz'
      change 0 < A z at hh
      change 1 < A z + A z
      omega⟩
    have hneq : u ≠ some (z, p) := fun he => hint (congrArg (fun t => t.2.2) (Option.some.inj he)).symm
    have ha : G.adj u (some (z, p)) :=
      some_adj_iff.mpr ⟨hu, hp, Or.inl (Or.inl ⟨rfl,
        fun he => hneq (congrArg (fun b => some (z, b)) he), hfull z hz' _ _ hu hp⟩)⟩
    exact ⟨hz, hz, erased_adj ha (erase_ne hu hp hneq)⟩
  have hn (z : Site) (p : ColouredPort Site) (hp : some (z, p) ∈ internalPorts S) : p.2 ≠ .inr 1 := by
    obtain ⟨_, _, _, _, _, _, he⟩ := internalPorts_form hp
    rw [congrArg (fun a => a.2.2) (Option.some.inj he)]
    exact Sum.inl_ne_inr
  have hleft := join x hx (Or.inl rfl) p (hv _ h.2.2.1 h.1) (hn _ _ h.2.2.1)
  have hright := join y hy (Or.inr rfl) r (hv _ h.2.2.2.1 h.2.1) (hn _ _ h.2.2.2.1)
  have hr : R (f (some (y, r))) (some (y, .inr 1)) :=
    ⟨hright.2.1, hright.1, ⟨hright.2.2.2.1, hright.2.2.1, hright.2.2.2.2.symm⟩⟩
  exact pairing_of_path hx hy hne H ((ReflTransGen.single hleft).trans (path.tail hr))

end Phi44.Proofs.GPPSPerc
