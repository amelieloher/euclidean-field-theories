module

public import Phi44.Statements.Foundations.P1b.Walk
public import Phi44.Proofs.P1.Walk.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Factorial tails for walks reaching the boundary of the comparison region. -/

public section

open MeasureTheory

namespace Phi44.Proofs.Walk

private theorem expTail_generating (n : ℕ) (t : ℝ) :
    expTail t n = generating (fun k => if n ≤ k then (8 : ℝ) ^ k else 0) t := by
  unfold expTail generating
  congr 1
  funext k
  by_cases hk : n ≤ k
  · simp only [ite_eq_left hk, term, mul_pow]
    ring
  · simp [hk, term]

private theorem expTail_coeff_bound (n k : ℕ) :
    |if n ≤ k then (8 : ℝ) ^ k else 0| ≤ 1 * 8 ^ k := by
  split <;> (rw [one_mul]; simp [abs_of_nonneg (show 0 ≤ (8 : ℝ) ^ k by positivity)])

theorem expTail_continuous (n : ℕ) : Continuous (fun t => expTail t n) := by
  simp_rw [expTail_generating]
  exact continuous_iff_continuousAt.mpr fun t =>
    (generating_deriv (expTail_coeff_bound n) t).continuousAt

private theorem expTail_succ_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => expTail r (n + 1)) (8 * expTail t n) t := by
  simp_rw [expTail_generating]
  refine (generating_deriv (expTail_coeff_bound (n + 1)) t).congr_deriv ?_
  simp only [generating, ← tsum_mul_left]
  congr 1
  funext k
  simp only [Nat.succ_le_succ_iff]
  by_cases h : n ≤ k
  · simp only [ite_eq_left h, term, pow_succ]
    ring
  · simp [h, term]

theorem integral_expTail (n : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, 8 * expTail s n) = expTail t (n + 1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => expTail_succ_deriv n s)
    (((expTail_continuous n).const_mul 8).intervalIntegrable _ _)]
  rw [expTail_generating (n + 1) 0, generating_zero (expTail_coeff_bound (n + 1))]
  simp

theorem expTail_succ_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : expTail t (n + 1) ≤ expTail t n := by
  refine (expTail_summable ht _).tsum_le_tsum (fun k => ?_) (expTail_summable ht _)
  by_cases hk : n + 1 ≤ k
  · simp [hk, show n ≤ k by omega]
  · rw [ite_eq_right hk]
    split <;> positivity

theorem rawKernel_sum_le_tail {t : ℝ} (ht : 0 ≤ t) (S : Finset Site) (n : ℕ)
    (hS : ∀ x ∈ S, n ≤ siteDistOne x 0) :
    ∑ x ∈ S, rawKernel t x ≤ expTail t n := by
  simp only [rawKernel, generating]
  rw [← Summable.tsum_finsetSum (fun x _ => summable_count_term t x)]
  refine (summable_sum (s := S) (fun x _ => summable_count_term t x)).tsum_le_tsum
    (fun k => ?_) (expTail_summable ht _)
  by_cases hk : n ≤ k
  · rw [ite_eq_left hk]
    simp only [term, ← Finset.mul_sum, mul_pow]
    have h : (∑ x ∈ S, (walkCount k x : ℝ)) ≤ 8 ^ k := by exact_mod_cast count_sum_le k S
    calc
      _ ≤ t ^ k / (k.factorial : ℝ) * 8 ^ k := by gcongr
      _ = _ := by ring
  · rw [ite_eq_right hk, Finset.sum_eq_zero]
    intro x hx
    have hc : walkCount k x = 0 := Nat.eq_zero_of_not_pos
      (fun h => hk ((hS x hx).trans (count_pos_dist h)))
    simp [hc, term]

end Phi44.Proofs.Walk
