module

public import SigmaModel.Proofs.Cost.LabelOne.Scales
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Uniform summation of the one-label telescope, L4880–L4913. -/

public section

open scoped BigOperators

namespace SigmaModel.CostLabelOne

/-- The finite telescope has its terminal value and the initial residual. -/
theorem telescope {E : Type*} [AddCommGroup E] (a : ℕ → E) (k : ℕ) :
    a 0 = a k + ∑ l ∈ Finset.range k, (a l - a (l + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- The inverse squares of positive lags have bounded mass. -/
theorem inverse_square_sum (k : ℕ) :
    ∑ l ∈ Finset.range k, (1 + ((k - l : ℕ) : ℝ))⁻¹ ^ 2 ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : ∀ l < k + 1, (1 + ((k + 1 - l : ℕ) : ℝ))⁻¹ ^ 2 ≤
        (((k + 1 - l : ℕ) : ℝ))⁻¹ - (1 + ((k + 1 - l : ℕ) : ℝ))⁻¹ := by
      intro l hl
      have h : 0 < (((k + 1 - l : ℕ) : ℝ)) := by exact_mod_cast (show 0 < k + 1 - l by omega)
      field_simp
      nlinarith
    apply (Finset.sum_le_sum fun l hl => hb l (Finset.mem_range.mp hl)).trans
    let a (l : ℕ) : ℝ := (1 + ((k + 1 - l : ℕ) : ℝ))⁻¹
    have ha (l : ℕ) (hl : l < k + 1) :
        (((k + 1 - l : ℕ) : ℝ))⁻¹ - (1 + ((k + 1 - l : ℕ) : ℝ))⁻¹ =
          a (l + 1) - a l := by
      have he : k + 1 - l = 1 + (k + 1 - (l + 1)) := by omega
      congr 1
      rw [he, Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_congr rfl (fun l hl => ha l (Finset.mem_range.mp hl))]
    have ht := telescope a (k + 1)
    have hsum : ∑ l ∈ Finset.range (k + 1), (a (l + 1) - a l) =
        -(∑ l ∈ Finset.range (k + 1), (a l - a (l + 1))) := by
      rw [← Finset.sum_neg_distrib]
      simp only [neg_sub]
    rw [hsum]
    have hnonneg : 0 ≤ a 0 := by dsimp [a]; positivity
    have hterminal : a (k + 1) = 1 := by simp [a]
    linarith

/-- The square root of the stiffness ratio is bounded by a linear polynomial in the lag. -/
theorem sqrt_strength_ratio {n L l k : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β B B' : ℝ} (hβ : 0 < β) (hB : 1 ≤ B) (hl : l ≤ k)
    (hk : IsRemaining n β ((L : ℝ) ^ k) B)
    (hrem : IsRemaining n β ((L : ℝ) ^ l) B') :
    Real.sqrt (B' / β) ≤
      Real.sqrt (max 1 (((n : ℝ) - 2) * Real.log L / (2 * Real.pi - 1))) *
        Real.sqrt (B / β) * (1 + ((k - l : ℕ) : ℝ)) := by
  let C := max 1 (((n : ℝ) - 2) * Real.log L / (2 * Real.pi - 1))
  have hC : 1 ≤ C := le_max_left _ _
  have hlag : 0 ≤ ((k - l : ℕ) : ℝ) := Nat.cast_nonneg _
  have hB' := strength_growth hn hL hB hl hk hrem
  have hle : B' ≤ C * B * (1 + ((k - l : ℕ) : ℝ)) ^ 2 := by
    calc
      B' ≤ B + C * ((k - l : ℕ) : ℝ) := by
        exact hB'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hlag))
      _ ≤ C * B + C * B * ((k - l : ℕ) : ℝ) := by gcongr <;> nlinarith
      _ = C * B * (1 + ((k - l : ℕ) : ℝ)) := by ring
      _ ≤ _ := by gcongr; nlinarith
  -- The factor of beta can be placed under the second square root.
  have he : C * B * (1 + ((k - l : ℕ) : ℝ)) ^ 2 / β =
      C * (B / β) * (1 + ((k - l : ℕ) : ℝ)) ^ 2 := by ring
  have hh := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle hβ.le)
  rwa [he, Real.sqrt_mul (mul_nonneg (by linarith : 0 ≤ C) (by positivity)),
    Real.sqrt_mul (by linarith : 0 ≤ C), Real.sqrt_sq (by linarith)] at hh

end SigmaModel.CostLabelOne
