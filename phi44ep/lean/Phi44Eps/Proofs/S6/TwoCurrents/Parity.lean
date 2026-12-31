module

public import Phi44Eps.Statements.S5.Currents
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sources and clusters

Every cluster of a current contains an even number of its sources (`sum_mem_cluster`). So the sources `{u,v}` lie in one cluster, and four sources lie in one cluster or in
two clusters with two of them in each (paper, proof of Lemma 6.4, line 1233).
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs.TwoCurrents

variable {V : Type*} [Fintype V]

theorem mem_cluster {m : Current V} {u v : V} : v ∈ m.cluster u ↔ m.graph.Reachable u v := by
  simp [Current.cluster]

theorem mem_cluster_comm {m : Current V} {u v : V} : v ∈ m.cluster u ↔ u ∈ m.cluster v := by
  rw [mem_cluster, mem_cluster, SimpleGraph.reachable_comm]

theorem mem_cluster_trans {m : Current V} {u v w : V} (h : v ∈ m.cluster u) (h' : w ∈ m.cluster v) : w ∈ m.cluster u :=
  mem_cluster.2 ((mem_cluster.1 h).trans (mem_cluster.1 h'))

theorem mem_cluster_add_left {k k' : Current V} {u v : V} (h : v ∈ k.cluster u) : v ∈ (k + k').cluster u := by
  refine mem_cluster.2 ((mem_cluster.1 h).mono ?_)
  rintro a b ⟨hd, hk⟩
  exact ⟨hd, Nat.add_pos_left hk _⟩

theorem mem_cluster_add_right {k k' : Current V} {u v : V} (h : v ∈ k'.cluster u) : v ∈ (k + k').cluster u := by
  rw [add_comm]
  exact mem_cluster_add_left h

variable [DecidableEq V]

theorem mem_sources_iff (k : Current V) (x : V) : x ∈ k.sources ↔ (k.degree x : ZMod 2) = 1 := by
  rw [Current.sources, mem_filter, ZMod.natCast_eq_one_iff_odd]
  simp only [mem_univ, true_and]

theorem cast_degree (k : Current V) (x : V) : (k.degree x : ZMod 2) = if x ∈ k.sources then 1 else 0 := by
  simp only [mem_sources_iff]
  generalize (k.degree x : ZMod 2) = p
  revert p
  decide

theorem degree_add (k k' : Current V) (x : V) : (k + k').degree x = k.degree x + k'.degree x := by
  simp only [Current.degree, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun e _ => by split_ifs <;> rfl

theorem sources_add (k k' : Current V) : (k + k').sources = k.sources ∆ k'.sources := by
  ext x
  rw [mem_symmDiff, mem_sources_iff, mem_sources_iff, mem_sources_iff, degree_add, Nat.cast_add]
  generalize (k.degree x : ZMod 2) = p
  generalize (k'.degree x : ZMod 2) = q
  revert p q
  decide

/-- The handshake lemma on a set of sites that no edge leaves. -/
theorem sum_degree_eq_zero (m : Current V) (C : Finset V) (hC : ∀ a b, m.graph.Adj a b → a ∈ C → b ∈ C) :
    ∑ x ∈ C, (m.degree x : ZMod 2) = 0 := by
  simp only [Current.degree, Nat.cast_sum]
  rw [sum_comm]
  refine sum_eq_zero fun ⟨e, he⟩ _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.2 h)
    obtain h0 | hpos := Nat.eq_zero_or_pos (m ⟨s(a, b), he⟩)
    · simp [h0]
    have h1 : m.graph.Adj a b := ⟨he, hpos⟩
    have hiff : a ∈ C ↔ b ∈ C := ⟨hC a b h1, hC b a h1.symm⟩
    simp only [Sym2.mem_iff, Nat.cast_ite, Nat.cast_zero, ← sum_filter, sum_const]
    by_cases ha : a ∈ C
    · have hf : ({x ∈ C | x = a ∨ x = b} : Finset V) = {a, b} := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨And.right, fun h => ⟨h.elim (fun h => h ▸ ha) (fun h => h ▸ hiff.1 ha), h⟩⟩
      rw [hf, card_pair hab, two_nsmul]
      exact CharTwo.add_self_eq_zero _
    · have hf : ({x ∈ C | x = a ∨ x = b} : Finset V) = ∅ := by
        refine filter_eq_empty_iff.2 fun x hx h => ?_
        exact h.elim (fun h => ha (h ▸ hx)) fun h => ha (hiff.2 (h ▸ hx))
      rw [hf, card_empty, zero_nsmul]

theorem cast_oddSites {ι : Type*} [Fintype ι] (x : ι → V) (v : V) :
    (if v ∈ oddSites x then (1 : ZMod 2) else 0) = ∑ i, if x i = v then 1 else 0 := by
  have h : v ∈ oddSites x ↔ ((#{i | x i = v} : ℕ) : ZMod 2) = 1 := by
    rw [oddSites, mem_filter, ZMod.natCast_eq_one_iff_odd]
    simp only [mem_univ, true_and]
  rw [← natCast_card_filter]
  simp only [h]
  generalize ((#{i | x i = v} : ℕ) : ZMod 2) = p
  revert p
  decide

/-- **Every cluster contains an even number of the sources.** -/
theorem sum_mem_cluster (m : Current V) {ι : Type*} [Fintype ι] {x : ι → V} (h : m.sources = oddSites x) (y : V) :
    ∑ i, (if x i ∈ m.cluster y then (1 : ZMod 2) else 0) = 0 := by
  refine Eq.trans ?_ (sum_degree_eq_zero m (m.cluster y) fun a b hab ha => mem_cluster.2 ((mem_cluster.1 ha).trans hab.reachable))
  simp only [cast_degree, h, cast_oddSites]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm
  rw [sum_ite_eq]

theorem sources_ne_single (m : Current V) (u : V) : m.sources ≠ oddSites ![u] := fun h => by
  have h' := sum_mem_cluster m h u
  simp [m.self_mem_cluster u] at h'

theorem mem_cluster_of_sources {m : Current V} {u v : V} (h : m.sources = oddSites ![u, v]) : v ∈ m.cluster u := by
  have h' := sum_mem_cluster m h u
  by_contra hv
  simp only [Fin.sum_univ_two, Matrix.cons_val, m.self_mem_cluster, hv, ite_true, ite_false] at h'
  revert h'
  decide

private theorem four_identity (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (h : (1 : ZMod 2) + (if p then 1 else 0) + (if q then 1 else 0) +
    (if r then 1 else 0) = 0) : (p ∧ q ∧ r) ∨ (p ∧ ¬ q ∧ ¬ r) ∨ (¬ p ∧ q ∧ ¬ r) ∨ (¬ p ∧ ¬ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp only [hp, hq, hr, ite_true, ite_false] at h ⊢ <;> revert h <;> decide

/-- Four sources are in one cluster, or in two clusters with two of them in each. -/
theorem four_sources {m : Current V} {u v w z : V} (h : m.sources = oddSites ![u, v, w, z]) :
    (v ∈ m.cluster u ∧ w ∈ m.cluster u ∧ z ∈ m.cluster u) ∨ (v ∈ m.cluster u ∧ w ∉ m.cluster u ∧ z ∉ m.cluster u ∧ z ∈ m.cluster w) ∨
      (v ∉ m.cluster u ∧ w ∈ m.cluster u ∧ z ∉ m.cluster u ∧ z ∈ m.cluster v) ∨
      (v ∉ m.cluster u ∧ w ∉ m.cluster u ∧ z ∈ m.cluster u ∧ w ∈ m.cluster v) := by
  have hu := sum_mem_cluster m h u
  have hv := sum_mem_cluster m h v
  have hw := sum_mem_cluster m h w
  simp only [Fin.sum_univ_four, Matrix.cons_val, m.self_mem_cluster, ite_true] at hu hv hw
  rcases four_identity _ _ _ hu with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact .inl ⟨h₁, h₂, h₃⟩
  · refine .inr (.inl ⟨h₁, h₂, h₃, ?_⟩)
    have a : u ∉ m.cluster w := fun h => h₂ (mem_cluster_comm.1 h)
    have b : v ∉ m.cluster w := fun h => h₂ (mem_cluster_trans h₁ (mem_cluster_comm.1 h))
    by_contra hc
    simp [a, b, hc] at hw
  · refine .inr (.inr (.inl ⟨h₁, h₂, h₃, ?_⟩))
    have a : u ∉ m.cluster v := fun h => h₁ (mem_cluster_comm.1 h)
    have b : w ∉ m.cluster v := fun h => h₁ (mem_cluster_trans h₂ (mem_cluster_comm.1 h))
    by_contra hc
    simp [a, b, hc] at hv
  · refine .inr (.inr (.inr ⟨h₁, h₂, h₃, ?_⟩))
    have a : u ∉ m.cluster v := fun h => h₁ (mem_cluster_comm.1 h)
    have b : z ∉ m.cluster v := fun h => h₁ (mem_cluster_trans h₃ (mem_cluster_comm.1 h))
    by_contra hc
    simp [a, b, hc] at hv

/-- The sites `w` and `w'` of one cluster may be added to the sources by the switching lemma. -/
theorem evenOnClusters_pair {m : Current V} {w w' : V} (h : w' ∈ m.cluster w) : m.EvenOnClusters (oddSites ![w, w']) := fun x => by
  obtain rfl | hne := eq_or_ne w w'
  · simp [oddSites_pair_self]
  rw [oddSites_pair hne]
  by_cases hw : w ∈ m.cluster x
  · rw [inter_eq_right.2 (insert_subset hw (singleton_subset_iff.2 (mem_cluster_trans hw h))), card_pair hne]
    exact even_two
  · have hw' : w' ∉ m.cluster x := fun h' => hw (mem_cluster_trans h' (mem_cluster_comm.1 h))
    rw [disjoint_iff_inter_eq_empty.1 (disjoint_insert_right.2 ⟨hw, disjoint_singleton_right.2 hw'⟩), card_empty]
    exact Even.zero

theorem oddSites_symmDiff {a b c d : V} : oddSites ![a, b] ∆ oddSites ![c, d] = oddSites ![a, b, c, d] := by
  ext v
  have h₁ : _ = (if a = v then (1 : ZMod 2) else 0) + if b = v then 1 else 0 := (cast_oddSites ![a, b] v).trans (Fin.sum_univ_two _)
  have h₂ : _ = (if c = v then (1 : ZMod 2) else 0) + if d = v then 1 else 0 := (cast_oddSites ![c, d] v).trans (Fin.sum_univ_two _)
  have h₃ : _ = (if a = v then (1 : ZMod 2) else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) + if d = v then 1 else 0 :=
    (cast_oddSites ![a, b, c, d] v).trans (Fin.sum_univ_four _)
  rw [add_assoc, ← h₁, ← h₂] at h₃
  rw [mem_symmDiff]
  by_cases h : v ∈ oddSites ![a, b] <;> by_cases h' : v ∈ oddSites ![c, d] <;> by_cases h'' : v ∈ oddSites ![a, b, c, d] <;>
    simp only [h, h', h'', ite_true, ite_false] at h₃ ⊢ <;> revert h₃ <;> decide

theorem oddSites_comm (a b : V) : oddSites ![a, b] = oddSites ![b, a] := by
  ext v
  rw [mem_oddSites_pair, mem_oddSites_pair, @Iff.comm (a = v)]

/-- `{u,v}` and `{v,w}` differ by `{u,w}`. -/
theorem oddSites_symmDiff_cancel (u v w : V) : oddSites ![u, v] ∆ oddSites ![v, w] = oddSites ![u, w] := by
  ext x
  simp only [mem_symmDiff, mem_oddSites_pair]
  tauto

end Phi44Eps.Proofs.TwoCurrents
