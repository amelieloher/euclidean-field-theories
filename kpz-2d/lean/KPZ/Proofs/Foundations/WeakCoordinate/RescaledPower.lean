module

public import KPZ.Statements.Foundations.WeakCoordinate
import Mathlib.Analysis.SpecificLimits.Normed

/-! The negative-binomial re-expansion in Section 6.5. -/

open Finset

namespace KPZ.Foundations

private theorem binomial_tail (a N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      |1 / (1 - x) ^ (a + 1) - ∑ n ∈ range N, ((n + a).choose a : ℝ) * x ^ n| ≤
        M * x ^ N := by
  let c : ℕ → ℝ := fun n => (n + a).choose a
  let M := ∑' n, c (n + N) * (1 / 2 : ℝ) ^ n
  have hc (n : ℕ) : 0 ≤ c n := Nat.cast_nonneg _
  have hs (x : ℝ) (hx : ‖x‖ < 1) : Summable (fun n => c (n + N) * x ^ n) := by
    by_cases hz : x = 0
    · subst x
      refine summable_of_ne_finset_zero (s := {0}) ?_
      intro n hn
      simp only [mem_singleton] at hn
      rw [zero_pow hn, mul_zero]
    · have h := (summable_nat_add_iff N).2 (hasSum_choose_mul_geometric_of_norm_lt_one a hx).summable
      simp only [pow_add] at h
      exact (summable_mul_right_iff (pow_ne_zero N hz)).1 (by simpa only [mul_assoc] using h)
  refine ⟨M, tsum_nonneg fun n => mul_nonneg (hc _) (by positivity), ?_⟩
  intro x hx hx'
  have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx]; linarith
  have h := hasSum_choose_mul_geometric_of_norm_lt_one a hn
  have heq : 1 / (1 - x) ^ (a + 1) - ∑ n ∈ range N, c n * x ^ n =
      (∑' n, c (n + N) * x ^ n) * x ^ N := by
    rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add N]
    simp only [c, add_sub_cancel_left, pow_add, ← mul_assoc, tsum_mul_right]
  have hnon : 0 ≤ ∑' n, c (n + N) * x ^ n :=
    tsum_nonneg fun n => mul_nonneg (hc _) (pow_nonneg hx _)
  rw [heq, abs_of_nonneg (mul_nonneg hnon (pow_nonneg hx _))]
  refine mul_le_mul_of_nonneg_right (Summable.tsum_le_tsum ?_ (hs x hn)
    (hs _ (by norm_num))) (pow_nonneg hx _)
  intro n
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' n) (hc _)

public theorem rescaledCouplingPowerTaylor : RescaledCouplingPowerTaylor.Stmt := by
  classical
  intro k
  choose M hM htail using binomial_tail
  let C := 1 + ∑ j ∈ range (k + 1), M (j - 1) (k + 1 - j)
  have hC : 0 < C := by
    dsimp [C]
    have := sum_nonneg (s := range (k + 1)) (fun i _ => hM (i - 1) (k + 1 - i))
    linarith
  refine ⟨C, hC, ?_⟩
  intro j hj hjk u b hu hb hub
  let N := k + 1 - j
  have hs : j - 1 + 1 = j := by omega
  have hNj : N + j = k + 1 := by dsimp [N]; omega
  have hNk : N ≤ k := by dsimp [N]; omega
  have hbound := htail (j - 1) N (u * b) (mul_nonneg hu.le hb) hub
  rw [hs] at hbound
  have hm : M (j - 1) N ≤ C := by
    have := single_le_sum (f := fun i => M (i - 1) (k + 1 - i))
      (fun i _ => hM _ _) (mem_range.mpr (show j < k + 1 by omega))
    dsimp [C, N]
    linarith
  have hsum : ∑ m ∈ Icc j k, ((m - 1).choose (j - 1) : ℝ) * b ^ (m - j) * u ^ m =
      u ^ j * ∑ n ∈ range N, ((n + (j - 1)).choose (j - 1) : ℝ) * (u * b) ^ n := by
    rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
    apply sum_congr rfl
    intro n _
    rw [show j + n - 1 = n + (j - 1) by omega, show j + n - j = n by omega, mul_pow, pow_add]
    ring
  rw [hsum, div_pow, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hu.le _)]
  calc
    _ ≤ u ^ j * (M (j - 1) N * (u * b) ^ N) :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg hu.le _)
    _ = M (j - 1) N * b ^ N * u ^ (k + 1) := by
      rw [mul_pow, ← hNj, pow_add]
      ring
    _ ≤ C * (1 + b) ^ k * u ^ (k + 1) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul hm ?_ (pow_nonneg hb _) hC.le)
        (pow_nonneg hu.le _)
      exact (pow_le_pow_left₀ hb (by linarith) N).trans
        (pow_le_pow_right₀ (by linarith) hNk)

end KPZ.Foundations
