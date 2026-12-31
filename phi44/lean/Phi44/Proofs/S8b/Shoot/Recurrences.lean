module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! Running sums of the inverse-coupling and logarithmic recurrences in paper lines 2312–2317. -/

namespace Phi44.Proofs

open Finset

/-- Summing the one-step error and the deviation of the coefficient from its
limit gives the error in the inverse coupling after (j) steps. -/
public theorem shooting_inverse_sum {j : ℕ} {G β e : ℕ → ℝ} {βstar : ℝ}
    (h : ∀ k < j, |G (k + 1) - G k - β k| ≤ e k) :
    |G j - G 0 - βstar * j| ≤
      (∑ k ∈ range j, e k) + ∑ k ∈ range j, |β k - βstar| := by
  calc
    |G j - G 0 - βstar * j| =
        |∑ k ∈ range j, (G (k + 1) - G k - βstar)| := by
      rw [sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul, mul_comm (j : ℝ)]
    _ ≤ ∑ k ∈ range j, |G (k + 1) - G k - βstar| := abs_sum_le_sum_abs _ _
    _ ≤ (∑ k ∈ range j, e k) + ∑ k ∈ range j, |β k - βstar| := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro k hk
      rw [show G (k + 1) - G k - βstar =
        (G (k + 1) - G k - β k) + (β k - βstar) by ring]
      exact (abs_add_le ..).trans (add_le_add_left (h k (mem_range.mp hk)) _)

/-- The logarithmic errors add when the couplings and the mass derivatives are positive. -/
public theorem shooting_log_sum {j : ℕ} {gm z e : ℕ → ℝ}
    (hg : ∀ k ≤ j, 0 < gm k) (hz : ∀ k ≤ j, 0 < z k)
    (h : ∀ k < j,
      |Real.log (z (k + 1) / z k) - 1 / 3 * Real.log (gm (k + 1) / gm k)| ≤ e k) :
    |Real.log (z j / z 0) - 1 / 3 * Real.log (gm j / gm 0)| ≤ ∑ k ∈ range j, e k := by
  let F (k : ℕ) := Real.log (z k) - 1 / 3 * Real.log (gm k)
  have he (k l : ℕ) (hk : k ≤ j) (hl : l ≤ j) :
      Real.log (z k / z l) - 1 / 3 * Real.log (gm k / gm l) = F k - F l := by
    rw [Real.log_div (hz k hk).ne' (hz l hl).ne', Real.log_div (hg k hk).ne' (hg l hl).ne']
    dsimp only [F]
    ring
  rw [he j 0 le_rfl (Nat.zero_le _), ← sum_range_sub F j]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hkj := mem_range.mp hk
  rw [← he (k + 1) k hkj hkj.le]
  exact h k hkj

end Phi44.Proofs
