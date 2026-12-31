module

public import KPZ.Statements.Sec06.Functions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The finite Taylor polynomial used for the log test in
Step 4 of the proof of Proposition 6.11. -/

noncomputable section

open scoped BigOperators

namespace KPZ.MeasurementExpansion

/-- Truncation of the real logarithm at one, in powers of one minus the variable. -/
@[expose] public def logPolynomial (k : ℕ) : MvPolynomial (Fin 1) ℝ :=
  ∑ i ∈ Finset.range (2*k+1),
    MvPolynomial.C (-(i+1 : ℝ)⁻¹) * (1 - MvPolynomial.X 0) ^ (i+1)

public theorem logPolynomial_eval (k : ℕ) (z : Fin 1 → ℝ) :
    MvPolynomial.eval z (logPolynomial k) =
      -(∑ i ∈ Finset.range (2*k+1), (1-z 0) ^ (i+1) / (i+1 : ℝ)) := by
  simp only [logPolynomial, map_sum, map_mul, MvPolynomial.eval_C, map_pow, map_sub,
    map_one, MvPolynomial.eval_X, Finset.sum_neg_distrib, neg_mul, div_eq_mul_inv]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  ring

public theorem logPolynomial_degree (k : ℕ) :
    (logPolynomial k).totalDegree ≤ 2*k+1 := by
  have hx : (1 - MvPolynomial.X (R := ℝ) (0 : Fin 1)).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    have hneg : (-MvPolynomial.X (R := ℝ) (0 : Fin 1)).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) hneg)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  exact (Nat.mul_le_mul_left (i + 1) hx).trans (by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hi))

public theorem logPolynomial_remainder (k : ℕ) (z : Fin 1 → ℝ) (hz : ‖z - 1‖ ≤ 1/2) :
    |Real.log (z 0) - MvPolynomial.eval z (logPolynomial k)| ≤
      2 * ‖z - 1‖ ^ (2*k+2) := by
  have h0 : |1 - z 0| ≤ ‖z - 1‖ := by
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (z - 1) 0
  have he := Real.abs_log_sub_add_sum_range_le ((h0.trans hz).trans_lt (by norm_num)) (2*k+1)
  rw [show 1 - (1 - z 0) = z 0 by ring] at he
  rw [logPolynomial_eval, sub_neg_eq_add, add_comm]
  refine he.trans ?_
  calc
    _ ≤ |1-z 0| ^ (2*k+1+1) / (1 / 2 : ℝ) := by
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [h0.trans hz])
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_comm, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h0 _) (by norm_num)

end KPZ.MeasurementExpansion
