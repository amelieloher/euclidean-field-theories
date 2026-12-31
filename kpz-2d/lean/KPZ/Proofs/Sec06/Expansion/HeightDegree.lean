module

public import KPZ.Defs.TrialOperators

/-! The formal height-degree restriction of the insertion recursion,
Step 5 of the proof of Theorem 6.4. -/

open MeasureTheory

namespace KPZ.Expansion

private theorem freeTransfer_zero_test (l : ENNReal) {n : ℕ} (r t : ℝ) :
    freeTransfer l r t (0 : (Fin n → Plane) → ℝ) = 0 := by
  funext X
  by_cases h : r < t
  · rw [freeTransfer, ite_eq_left h]
    simp only [Pi.zero_apply, mul_zero, integral_zero]
  · rw [freeTransfer, ite_eq_right h]

/-- At each insertion the formal degree can increase by at most two. -/
public theorem profileTrialTest_eq_zero_of_degree (η : Mollifier) (d : ℝ) (l : ENNReal)
    (s : ℝ) (D : ℕ → ℝ) {n : ℕ} (f : (Fin n → Plane) → ℝ) :
    ∀ q c, 2 * q < c → ∀ t,
      profileTrialTest η d l s D f q t c = 0 := by
  intro q
  induction q with
  | zero =>
    intro c hc t
    simp only [profileTrialTest, ite_eq_right (show c ≠ 0 by omega)]
  | succ q ih =>
    intro c hc t
    funext X
    rw [profileTrialTest]
    have hi (r : ℝ) :
        insertion (periodize l (trialProfile η d (D q)))
          (profileTrialTest η d l s D f q r) c = 0 := by
      have h₀ := ih c (by omega) r
      have h₁ := ih (c-1) (by omega) r
      have h₂ := ih (c-2) (by omega) r
      funext Y
      simp only [insertion, insertionJet, h₀, h₁, h₂, ite_self, Pi.zero_apply, mul_zero, zero_mul,
        sub_zero, add_zero, zero_div, Finset.sum_const_zero]
    simp only [hi, freeTransfer_zero_test, Pi.zero_apply, intervalIntegral.integral_zero]

/-- The two future insertions at total order at most `j` cannot produce the
given height degrees if either counting criterion already fails. -/
public theorem futureDegree_obstruction {q₁ q₂ r₁ r₂ j : ℕ} (hq : q₁ + q₂ ≤ j)
    (h : 2 * j < r₁ + r₂ ∨ j < (if 0 < r₁ then 1 else 0) + (if 0 < r₂ then 1 else 0)) :
    2 * q₁ < r₁ ∨ 2 * q₂ < r₂ := by
  rcases h with h | h
  · omega
  · by_cases h₁ : 0 < r₁ <;> by_cases h₂ : 0 < r₂ <;> simp only [h₁, h₂, ite_true, ite_false] at h <;> omega

end KPZ.Expansion
