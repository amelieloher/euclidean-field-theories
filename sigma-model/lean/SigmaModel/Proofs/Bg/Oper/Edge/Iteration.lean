module

public import SigmaModel.Statements.Bg.Oper.Edge
import Mathlib.Tactic.Linarith

/-!
# EdgeIteration

Dyadic Cauchy–Schwarz iteration (L6599–L6604).


-/

public section

namespace SigmaModel.Bg

theorem EdgeIteration.proof : EdgeIteration.Stmt := by
  intro x M h0 hc hM
  by_contra! hlt
  have hx0 : 0 < x 0 := by
    rcases (h0 0).lt_or_eq with h | h
    · exact h
    · have h1 := hc 1
      rw [← h] at h1 hlt
      nlinarith
  let r := x 1 / x 0
  have hr : 1 < r := (one_lt_div hx0).2 hlt
  have key (k : ℕ) : x 0 * r ^ (2 ^ k) ≤ x (2 ^ k) := by
    induction k with
    | zero => simp [r, mul_div_cancel₀ _ hx0.ne']
    | succ k ih =>
      have hs := (pow_le_pow_left₀ (by positivity : 0 ≤ x 0 * r ^ (2 ^ k)) ih 2)
        |>.trans (hc (2 ^ k))
      apply le_of_mul_le_mul_left _ hx0
      rw [pow_succ 2 k, mul_comm (2 ^ k) 2]
      simpa only [pow_mul, mul_pow, pow_two, mul_assoc, mul_left_comm] using hs
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / x 0) hr
  have h := hk.trans_le (pow_le_pow_right₀ hr.le (Nat.lt_two_pow_self (n := k)).le)
  rw [div_lt_iff₀ hx0, mul_comm] at h
  exact (h.trans_le ((key k).trans (hM _))).false

end SigmaModel.Bg
