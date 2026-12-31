module

public import YMFlow.M1.Proofs.Pointwise.Ups2

@[expose] public section

namespace YMFlow.M1.Pointwise

theorem Dlog_nonneg (j : ℕ) {Bm : ℝ} (hBm : 0 ≤ Bm) : 0 ≤ Dlog j Bm := by
  unfold Dlog
  refine Finset.sum_nonneg fun i _ => ?_
  have : (0 : ℝ) ≤ (i : ℝ) * (j * Bm * i) := by positivity
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (pow_nonneg this _)

theorem Dlog_le_sum {j : ℕ} (hj : j ≤ 6) (Bm : ℝ) (hBm : 0 ≤ Bm) :
    Dlog j Bm ≤ ∑ k ∈ Finset.range 7, Dlog k Bm :=
  Finset.single_le_sum (f := fun k => Dlog k Bm) (fun k _ => Dlog_nonneg k hBm)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem num_B {α CR : ℝ} (hα : 1 ≤ α) (hCR : 0 ≤ CR) {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (if i = 1 ∨ i = 2 then CR * α else CR * α ^ 2) ≤ CR * α ^ k := by
  have hk : 1 ≤ k := hi1.trans hik
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (le_self_pow₀ hα (by omega)) hCR
  · have : 2 ≤ k := by omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hα this) hCR

theorem num_gamma {α γ Cw : ℝ} (hα : 1 ≤ α) (hγ0 : 0 ≤ γ) (hγ : γ ≤ Cw * α) (hCw : 1 ≤ Cw) {k : ℕ}
    (hk6 : k ≤ 6) : γ ^ k ≤ Cw ^ 6 * α ^ k := by
  calc γ ^ k ≤ (Cw * α) ^ k := pow_le_pow_left₀ hγ0 hγ k
    _ = Cw ^ k * α ^ k := mul_pow _ _ _
    _ ≤ Cw ^ 6 * α ^ k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCw hk6) (by positivity)

end YMFlow.M1.Pointwise
