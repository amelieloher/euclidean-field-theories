module

public import YMFlow.M3.Proofs.Graphs.Enum2
public import YMFlow.Lib.Graphs.XP1

/-!
# x.graphs, stage 6s: the degrees of the vertices

In a connected graph of order `β^{-1}` with lines no vertex is one of `W_{∞,2}`, a vertex which is not one of `Φ` has one or two
slots, and there are at most two vertices.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow Equiv

variable {n m : ℕ} {Γ : VacGraph n m}

theorem deg_pos (h : Γ.IsConnected) (hm : 0 < m) (v : Fin n) : 1 ≤ Γ.deg v := by
  have key : ∀ s, Γ.vert s = v → 1 ≤ Γ.deg v := fun s hs =>
    Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
  by_cases q : Γ.vert ⟨0, hm⟩ = v
  · exact key _ q
  · obtain ⟨w⟩ := h.preconnected v (Γ.vert ⟨0, hm⟩)
    cases w with
    | nil => exact absurd rfl q
    | cons ha _ =>
      obtain ⟨-, ⟨s, h1, -⟩ | ⟨s, -, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 ha
      · exact key s h1
      · exact key _ h2

/-- The count of the slots. -/
theorem count (h : Good Γ) (hm : 0 < m) (v : Fin n) :
    Γ.deg v + n + 2 * Γ.numKind .w2 ≤ 2 + if Γ.kind v = .phi then 3 else 1 := by
  have h1 := YMFlow.Lib.Graphs.sum_deg Γ
  have h2 : ∀ w, (1 + if Γ.kind w = .phi then 2 else 0) ≤ Γ.deg w := fun w => by
    split_ifs with q
    · exact h.1.2.2 w q
    · exact deg_pos h.2.1 hm w
  have h3 : ∑ w, (1 + if Γ.kind w = .phi then 2 else 0) = n + 2 * Γ.numKind .phi := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [smul_eq_mul, mul_one]
    rw [mul_comm]
    rfl
  have h4 := Finset.add_sum_erase Finset.univ (fun w => Γ.deg w) (Finset.mem_univ v)
  have h5 := Finset.add_sum_erase Finset.univ (fun w => 1 + if Γ.kind w = .phi then 2 else 0) (Finset.mem_univ v)
  have h6 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ.erase v) => h2 w
  have h7 := h.2.2
  unfold VacGraph.order2 at h7
  have h8 : (1 + if Γ.kind v = .phi then 2 else 0) = if Γ.kind v = .phi then 3 else 1 := by split_ifs <;> rfl
  omega

theorem n_le (h : Good Γ) (hm : 0 < m) : n ≤ 2 := by
  have h1 := count h hm (Γ.vert ⟨0, hm⟩)
  have h2 := deg_pos h.2.1 hm (Γ.vert ⟨0, hm⟩)
  split_ifs at h1 with q
  · have := h.1.2.2 _ q
    omega
  · omega

theorem no_w2 (h : Good Γ) (hm : 0 < m) (v : Fin n) : Γ.kind v ≠ .w2 := fun q => by
  have h1 := count h hm v
  have h2 := deg_pos h.2.1 hm v
  have h3 : 1 ≤ Γ.numKind .w2 := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩⟩
  rw [if_neg (by rw [q]; decide)] at h1
  have := v.2
  omega

theorem deg_two (h : Good Γ) (hm : 0 < m) (v : Fin n) (q : Γ.kind v ≠ .phi) : Γ.deg v = 1 ∨ Γ.deg v = 2 := by
  have h1 := count h hm v
  have h2 := deg_pos h.2.1 hm v
  rw [if_neg q] at h1
  have := v.2
  omega

theorem good_gMap (h : Good Γ) (hm : 0 < m) (p : Perm (Fin n) × Perm (Fin m)) : Good (gMap p Γ) := by
  have h1 := n_le h hm
  match n, Γ, h, p, h1 with
  | 0, Γ, h, _, _ => exact absurd h (good_zero Γ)
  | 1, Γ, h, p, _ => exact (good_one _).2 (goodD_of p Γ ((good_one Γ).1 h))
  | 2, Γ, h, p, _ => exact (good_two _).2 (goodD_of p Γ ((good_two Γ).1 h))
  | (k + 3), _, _, _, h1 => omega

end YMFlow.M3.Proofs.Graphs
