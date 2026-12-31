module

public import SigmaModel.Statements.Bg.Polymer.TourCount
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Tauto

/-!
# Closed tours of connected supports

Proves `SupportTour.Stmt` for the tree tours in L1053, L1578, L1675, L2878–L2880,
L2914 and L2990 of the paper.

Adapted from the balaban-lean repository, `Balaban/Polymer/Animals.lean`
(Apache-2.0, repository file `LICENSE`). The tour returns to its root.
-/

public section

namespace SigmaModel.Bg

open SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Insert a detour to a neighbour `u` of a vertex `a` visited by a walk. -/
private theorem exists_detour {x e a u : V} (q : G.Walk x e) (ha : a ∈ q.support)
    (h : G.Adj a u) : ∃ p : G.Walk x e, p.length = q.length + 2 ∧
      p.support.toFinset = insert u q.support.toFinset := by
  classical
  induction q with
  | @nil x' =>
    have hax : a = x' := by simpa using ha
    subst hax
    refine ⟨Walk.cons h (Walk.cons h.symm Walk.nil), by simp, ?_⟩
    ext t; simp
  | @cons x' b c hxb q ih =>
    by_cases hax : a = x'
    · subst hax
      refine ⟨Walk.cons h (Walk.cons h.symm (Walk.cons hxb q)), by simp, ?_⟩
      ext t; simp
    · have haq : a ∈ q.support := by
        exact (List.mem_cons.mp ha).resolve_left hax
      obtain ⟨p, hl, hs⟩ := ih haq
      refine ⟨Walk.cons hxb p, by simp [hl], ?_⟩
      ext t; simp [hs]; tauto

/-- In a connected induced subgraph with at least two vertices every vertex has a neighbour. -/
private theorem exists_adj_mem_of_connected {S : Finset V}
    (hc : (G.induce (S : Set V)).Connected) (h2 : 2 ≤ S.card) {z : V} (hz : z ∈ S) :
    ∃ z' ∈ S, G.Adj z z' := by
  classical
  obtain ⟨a, ha, hza⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le one_lt_two h2) z
  obtain ⟨p⟩ := hc.preconnected ⟨z, hz⟩ ⟨a, ha⟩
  cases p with
  | nil => exact absurd rfl hza
  | @cons _ v _ hadj _ =>
    exact ⟨v.1, v.2, hadj⟩

/-- Deleting a suitable vertex preserves connectivity of a nonsingleton support. -/
private theorem exists_connected_erase {S : Finset V}
    (hc : (G.induce (S : Set V)).Connected) (hS : 1 < S.card) :
    ∃ u ∈ S, (G.induce (↑(S.erase u) : Set V)).Connected := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  have : Nontrivial (↥(S : Set V)) :=
    ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
  obtain ⟨u, hu⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
  let f : (G.induce (S : Set V)).induce {u}ᶜ →g G.induce (↑(S.erase u.1) : Set V) :=
    { toFun := fun v => ⟨v.1.1, by
        have h : v.1 ≠ u := v.2
        exact Finset.mem_erase.mpr ⟨fun he => h (Subtype.ext he), v.1.2⟩⟩
      map_rel' := fun h => h }
  refine ⟨u.1, u.2, hu.map f ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
  exact ⟨⟨⟨y, hmem⟩, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩

private theorem exists_closed_walk_of_connected (n : ℕ) :
    ∀ (x : V) (S : Finset V), x ∈ S → S.card = n + 1 → (G.induce (S : Set V)).Connected →
      ∃ p : G.Walk x x, p.length = 2 * n ∧ p.support.toFinset = S := by
  classical
  induction n with
  | zero =>
    intro x S hx hc _
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    obtain rfl := Finset.mem_singleton.1 hx
    exact ⟨Walk.nil, by simp, by simp⟩
  | succ n ih =>
    intro x S hx hc hconn
    have h2 : 2 ≤ S.card := by omega
    obtain ⟨u, huS, hconn'⟩ := exists_connected_erase G hconn (by omega)
    have hcard : (S.erase u).card = n + 1 := by
      rw [Finset.card_erase_of_mem huS]
      omega
    by_cases hux : u = x
    · subst u
      obtain ⟨y, hyS, hxy⟩ := exists_adj_mem_of_connected G hconn h2 hx
      have hyx : y ≠ x := fun h => G.loopless.irrefl x (h ▸ hxy)
      have hyE : y ∈ S.erase x := Finset.mem_erase.2 ⟨hyx, hyS⟩
      obtain ⟨q, hlen, hsup⟩ := ih y (S.erase x) hyE hcard hconn'
      refine ⟨(Walk.cons hxy q).concat hxy.symm, by simp [hlen]; omega, ?_⟩
      have hmem : ∀ t, t ∈ q.support ↔ t ∈ S.erase x := fun t => by rw [← hsup]; simp
      ext t
      simp only [Walk.support_concat, Walk.support_cons,
        List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hmem,
        Finset.mem_erase]
      constructor
      · rintro ((h | h) | h)
        · exact h ▸ hx
        · exact h.2
        · exact h ▸ hx
      · intro h
        by_cases htx : t = x
        · exact Or.inl (Or.inl htx)
        · exact Or.inl (Or.inr ⟨htx, h⟩)
    · have hxE : x ∈ S.erase u := Finset.mem_erase.2 ⟨fun h => hux h.symm, hx⟩
      obtain ⟨q, hlen, hsup⟩ := ih x (S.erase u) hxE hcard hconn'
      obtain ⟨a, haS, hua⟩ := exists_adj_mem_of_connected G hconn h2 huS
      have haE : a ∈ S.erase u :=
        Finset.mem_erase.2 ⟨fun h => G.loopless.irrefl u (h ▸ hua), haS⟩
      have haq : a ∈ q.support := by rw [← List.mem_toFinset, hsup]; exact haE
      obtain ⟨p, hl, hs⟩ := exists_detour G q haq hua.symm
      refine ⟨p, by omega, ?_⟩
      rw [hs, hsup, Finset.insert_erase huS]

theorem SupportTour.proof : SupportTour.Stmt := by
  intro V G D x hx hc
  have : 0 < D.card := Finset.card_pos.mpr ⟨x, hx⟩
  obtain ⟨p, h1, h2⟩ := exists_closed_walk_of_connected G (D.card - 1) x D hx (by omega) hc
  exact ⟨p, h1, h2⟩

end SigmaModel.Bg
