module

public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Proofs.Compact.Increment.Geometry
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # CompactMoveGraphDegree (P2:L1762–1765)

Count labels by the blocks in a wrapped coordinate square that their moves touch.
-/

public section

namespace SigmaModel
namespace CompactMoveGraphDegree

open Compact CompactPass ScreenChains

private theorem card_labels_in_square {R : ℕ} {J : Type*} [Fintype J]
    (moving : J → Finset (Site R R)) (labels : Finset J)
    (x : Site R R) (r N : ℕ)
    (hmult : ∀ o, (Finset.univ.filter fun j => o ∈ moving j).card ≤ N)
    (hcover : ∀ j ∈ labels, ∃ o ∈ ball x r, o ∈ moving j) :
    labels.card ≤ N * (2 * r + 1) ^ 2 := by
  classical
  let atBlock (o : Site R R) := Finset.univ.filter fun j => o ∈ moving j
  have hsub : labels ⊆ (ball x r).biUnion atBlock := by
    intro j hj
    obtain ⟨o, ho, hm⟩ := hcover j hj
    exact Finset.mem_biUnion.mpr ⟨o, ho, by simp [atBlock, hm]⟩
  calc
    labels.card ≤ ((ball x r).biUnion atBlock).card := Finset.card_le_card hsub
    _ ≤ (ball x r).card * N := Finset.card_biUnion_le_card_mul _ _ _ fun o _ => hmult o
    _ ≤ N * (2 * r + 1) ^ 2 := by
      rw [mul_comm N]
      exact Nat.mul_le_mul_right N (ball_card_le_square x r)

theorem proof : CompactMoveGraphDegree.Stmt := by
  intro X Y J _ R n _ _ block obs rules k D N hrules hmult
  classical
  have moving_near (x : Site R R) (r : ℕ) (j : J)
      (hc : siteMaxDist x (rules j).centre ≤ r) :
      ∃ o ∈ ball x (r + k), o ∈ (rules j).moving := by
    obtain ⟨o, ho⟩ := (hrules j).1
    have hmo := (mem_ball_iff _ _ _).mp ((hrules j).2.1 ho)
    have htri := maxDist_triangle x (rules j).centre o
    exact ⟨o, (mem_ball_iff _ _ _).mpr (by omega), ho⟩
  constructor
  · intro x
    refine (card_labels_in_square (fun j => (rules j).moving) _ x (D + k) N
      hmult ?_).trans (Nat.mul_le_mul_left N (Nat.pow_le_pow_left (by omega) 2))
    intro j hj
    have hx := (Finset.mem_filter.mp hj).2
    have hp := (mem_ball_iff _ _ _).mp ((hrules j).2.2 hx)
    rw [maxDist_comm] at hp
    exact moving_near x D j hp
  · intro j
    refine (card_labels_in_square (fun j => (rules j).moving) _ (rules j).centre
      (2 * D + k) N hmult ?_).trans (Nat.mul_le_mul_left N (Nat.pow_le_pow_left (by omega) 2))
    intro j' hj'
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hj').2
    obtain ⟨hz', hz⟩ := Finset.mem_inter.mp hz
    have h₁ := (mem_ball_iff _ _ _).mp ((hrules j).2.2 hz)
    have h₂ := (mem_ball_iff _ _ _).mp ((hrules j').2.2 hz')
    rw [maxDist_comm] at h₂
    have ht := maxDist_triangle (rules j).centre z (rules j').centre
    exact moving_near (rules j).centre (2 * D) j' (by omega)

end CompactMoveGraphDegree
end SigmaModel
