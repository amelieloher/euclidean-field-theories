module

public import SigmaModel.Statements.Pin.Local

/-! Common folding and cutoff preserve the two zero sums of L4528–L4531. -/

public section

namespace SigmaModel.PinZeroSums

open Finset

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

/-- Folding the two site indices of a kernel preserves vanishing site marginals. -/
theorem folded_zero_sums [DecidableEq G] (pull : H → G) (K : LiftLabel H n → LiftLabel H n → ℝ)
    (h₁ : ∀ a k, (∑ u : H, K (u,a) k) = 0)
    (h₂ : ∀ j b, (∑ v : H, K j (v,b)) = 0)
    (a b : Bg.RotPlane n) (Y Z : G) :
    let F := fun (u v : G) => ∑ j : H, ∑ k : H,
      if pull j = u ∧ pull k = v then K (j,a) (k,b) else 0
    (∑ u, F u Z) = 0 ∧ (∑ v, F Y v) = 0 := by
  classical
  dsimp only
  constructor
  · calc
      _ = ∑ u : G, ∑ k : H, ∑ j : H,
          if pull j = u ∧ pull k = Z then K (j,a) (k,b) else 0 := by
        exact sum_congr rfl fun u _ => sum_comm
      _ = ∑ k : H, ∑ j : H, ∑ u : G,
          if pull j = u ∧ pull k = Z then K (j,a) (k,b) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_comm
      _ = ∑ k : H, if pull k = Z then ∑ j : H, K (j,a) (k,b) else 0 := by
        apply sum_congr rfl
        intro k _
        by_cases hk : pull k = Z <;> simp [hk]
      _ = 0 := by simp [h₁]
  · calc
      _ = ∑ j : H, ∑ k : H, ∑ v : G,
          if pull j = Y ∧ pull k = v then K (j,a) (k,b) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm
      _ = ∑ j : H, if pull j = Y then ∑ k : H, K (j,a) (k,b) else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases hj : pull j = Y <;> simp [hj]
      _ = 0 := by simp [h₂]

end SigmaModel.PinZeroSums

