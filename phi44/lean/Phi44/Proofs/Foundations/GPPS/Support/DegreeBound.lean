module

public import Phi44.Proofs.Foundations.GPPS.Support.ExchangeTilt
public import Phi44.Proofs.Foundations.GPPS.Support.VertexGlue
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Vertex degrees and the cost of splitting the joining vertex

A multiplicity cutoff bounds the sum of all degrees. If both selected
vertices have bounded degree, the occupied edges at the joining vertex
have a bounded number of possible allocations between the old components.
-/

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def occupiedNeighbors {V : Type} [Fintype V] (n : Current V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y => y ≠ x ∧ 0 < n s(x, y)

theorem mem_occupiedNeighbors {V : Type} [Fintype V] {n : Current V} {x y : V} :
    y ∈ occupiedNeighbors n x ↔ y ≠ x ∧ 0 < n s(x, y) := by
  classical
  simp [occupiedNeighbors]

theorem degree_eq_neighbor_sum {V : Type} [Fintype V] (n : Current V) (x : V) :
    (by classical exact degree n x = ∑ y : V, if y = x then 0 else n s(x, y)) := by
  classical
  unfold degree
  rw [Finsupp.sum_fintype n _ (fun e => by split <;> rfl)]
  have he (b : Edge V) : b ∈ Finset.univ.map (Sym2.mkEmbedding x) ↔ x ∈ b := by
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective b
    change (s(u, v) : Edge V) ∈ _ ↔ x ∈ s(u, v)
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, h⟩
      exact h ▸ (Sym2.mem_mk_left x y)
    · intro h
      rcases Sym2.mem_iff.mp h with rfl | rfl
      · exact ⟨v, rfl⟩
      · exact ⟨u, Sym2.eq_swap⟩
  let f (b : Edge V) := if x ∈ b ∧ ¬ b.IsDiag then n b else 0
  have heq : ∑ b ∈ Finset.univ.map (Sym2.mkEmbedding x), f b = ∑ b : Edge V, f b :=
    Finset.sum_subset (Finset.subset_univ _) (fun e _ he' => by
      have hm := mt (he e).mpr he'
      simp [f, hm])
  change (∑ b : Edge V, f b) = _
  rw [← heq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  change (if x ∈ s(x, y) ∧ ¬ (s(x, y) : Edge V).IsDiag then n s(x, y) else 0) = _
  simp only [Sym2.mk_isDiag_iff]
  by_cases hy : y = x
  · simp [hy]
  · simp [hy, Ne.symm hy]

theorem occupiedNeighbors_card_le_degree {V : Type} [Fintype V] (n : Current V) (x : V) :
    (occupiedNeighbors n x).card ≤ degree n x := by
  classical
  rw [degree_eq_neighbor_sum]
  calc
    _ = ∑ y : V, if y ∈ occupiedNeighbors n x then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    _ ≤ _ := Finset.sum_le_sum fun y _ => by
      by_cases h : y ∈ occupiedNeighbors n x
      · obtain ⟨hne, hp⟩ := mem_occupiedNeighbors.mp h
        rw [ite_eq_left h, ite_eq_right hne]
        exact hp
      · simp [h]

theorem multiplicity_add {V : Type} (n m : Current V) :
    multiplicity (n + m) = multiplicity n + multiplicity m := by
  unfold multiplicity
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem sum_degree_le_multiplicity {V : Type} [Fintype V] (n : Current V) :
    (∑ x : V, degree n x) ≤ 2 * multiplicity n := by
  classical
  unfold degree multiplicity Finsupp.sum
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective b
  change (∑ x : V, if x ∈ s(u, v) ∧ ¬ (s(u, v) : Edge V).IsDiag
      then n s(u, v) else 0) ≤ _
  by_cases hn : u = v
  · simp [hn]
  simp only [Sym2.mk_isDiag_iff, hn, not_false_eq_true, and_true]
  rw [← Finset.sum_filter]
  have he : (Finset.univ : Finset V).filter (· ∈ s(u, v)) = {u, v} := by
    ext z
    simp [Sym2.mem_iff]
  rw [he, Finset.sum_pair hn]
  change n s(u, v) + n s(u, v) ≤ 2 * n s(u, v)
  rw [two_mul]

theorem gluedCurrent_degree {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (n : Current V) {x y : V} (hx : x ∈ A) (hy : y ∉ A)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0) :
    degree (gluedCurrent A x y n) x = degree n x + degree n y := by
  classical
  rw [degree_eq_neighbor_sum, degree_eq_neighbor_sum, degree_eq_neighbor_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hxy : x ≠ y := fun he => hy (he ▸ hx)
  by_cases hzx : z = x
  · subst z
    have hh : n s(y, x) = 0 := Sym2.eq_swap ▸ hcut x hx y hy
    simp [hxy, hh]
  · by_cases hzy : z = y
    · subst z
      have hh := gluedCurrent_vacated A hx hy n x
      rw [show (s(x, y) : Edge V) = s(y, x) from Sym2.eq_swap]
      simp [hzx, hh, show n s(y, x) = 0 from Sym2.eq_swap ▸ hcut x hx y hy]
    · simp only [hzx, hzy, ite_false, gluedCurrent_at_join A n hx hy hzx hzy hcut]

end Phi44.Proofs.GPPSSupport
