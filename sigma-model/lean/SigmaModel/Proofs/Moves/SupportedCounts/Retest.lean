module

public import SigmaModel.Proofs.Moves.EndCounts.Words
public import SigmaModel.Proofs.Moves.Retest.GraphDegree
public import SigmaModel.Proofs.Moves.Retest.RetestCount

/-! # The attempts at a label, for any blocking map (P2:L1762–1767)

`MoveEndCounts.retest_bound` for arbitrary sites, observation sites and blocking maps,
with the constant factored as `A * D ^ 2`. Serves CompactSupportedCounts.
-/

public section

namespace SigmaModel.CompactSupportedCounts

open Compact

/-- With `N` failures per block the attempts at one label are at most `A * D ^ 2`. -/
theorem retest_count_le {X Y J : Type} [Fintype J] [DecidableEq J] {n R : ℕ} [NeZero R]
    (hR : 3 ≤ R) {block : X → Site R R} {obs : Y → Site R R}
    (rules : J → MoveRule X Y (Site R R) block obs n) (k D Λ N : ℕ) (hD : 1 ≤ D)
    (hr : ∀ j, (rules j).moving.Nonempty ∧ (rules j).moving ⊆ ball (rules j).centre k ∧
      (rules j).patch ⊆ ball (rules j).centre D)
    (hΛ : ∀ x, (Finset.univ.filter fun j => x ∈ (rules j).moving).card ≤ Λ)
    (w : List (Attempt rules)) (hreset : resetCondition w)
    (hN : ∀ o, (w.filter (touches o)).length ≤ N) (j : J) :
    (w.filter fun a => decide (a.1 = j)).length ≤
      (1 + (1 + Λ * (4 * k + 9) ^ 2) * (2 * k + 1) ^ 2 * N) * D ^ 2 := by
  have hdeg := (CompactMoveGraphDegree.proof X Y J R n hR block obs rules k D Λ hr hΛ).2
  have hcount : (w.filter fun a => decide (a.1 = j)).length ≤
      1 + (1 + Λ * (8 * D + 4 * k + 1) ^ 2) * (2 * k + 1) ^ 2 * N := by
    refine compactRetestAssembly CompactRetestCount.proof X Y (Site R R) J block obs n rules w N
      ((2 * k + 1) ^ 2) (1 + Λ * (8 * D + 4 * k + 1) ^ 2) (fun j => (hr j).1) hreset hN
      (fun j => (Finset.card_le_card (hr j).2.1).trans (MovePotential.ball_card_bound _ k))
      (fun j => ?_) j
    refine le_trans (Finset.card_le_card (t := insert j (Finset.univ.filter fun j' =>
      (rules j').patch ∩ (rules j).patch ≠ ∅)) ?_) ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact (Finset.card_insert_le _ _).trans (by
        rw [Nat.add_comm]
        exact Nat.add_le_add_left (hdeg j) 1)
  refine hcount.trans ?_
  have h1 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
  have h2 : 8 * D + 4 * k + 1 ≤ (4 * k + 9) * D := by nlinarith
  have h3 : 1 + Λ * (8 * D + 4 * k + 1) ^ 2 ≤ (1 + Λ * (4 * k + 9) ^ 2) * D ^ 2 := by
    have h := Nat.mul_le_mul_left Λ (Nat.pow_le_pow_left h2 2)
    rw [mul_pow, ← mul_assoc] at h
    rw [add_mul, one_mul]
    exact Nat.add_le_add h1 h
  calc 1 + (1 + Λ * (8 * D + 4 * k + 1) ^ 2) * (2 * k + 1) ^ 2 * N
      ≤ D ^ 2 + (1 + Λ * (4 * k + 9) ^ 2) * D ^ 2 * (2 * k + 1) ^ 2 * N :=
        Nat.add_le_add h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3))
    _ = (1 + (1 + Λ * (4 * k + 9) ^ 2) * (2 * k + 1) ^ 2 * N) * D ^ 2 := by ring

end SigmaModel.CompactSupportedCounts
