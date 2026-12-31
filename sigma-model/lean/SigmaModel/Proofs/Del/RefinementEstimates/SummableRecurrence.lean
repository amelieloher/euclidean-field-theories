module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Summable multiplicative increments for DelRefinementEstimates
The scalar product bound used for the radii in P2:L4408–4412.
-/

public section

namespace SigmaModel.DelRefinementEstimates

/-- A nonnegative initial value under summable multiplicative increments is bounded. -/
theorem le_exp_tsum_of_le_step {x a : ℕ → ℝ} (hx : 0 ≤ x 0)
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (hstep : ∀ j, x (j+1) ≤ (1+a j)*x j) (j : ℕ) :
    x j ≤ Real.exp (∑' n, a n) * x 0 := by
  have hpartial (m : ℕ) : x m ≤ Real.exp (∑ n ∈ Finset.range m, a n) * x 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        x (m+1) ≤ (1+a m)*x m := hstep m
        _ ≤ (1+a m)*(Real.exp (∑ n ∈ Finset.range m, a n) * x 0) :=
          mul_le_mul_of_nonneg_left ih (by linarith [ha m])
        _ ≤ Real.exp (a m)*(Real.exp (∑ n ∈ Finset.range m, a n) * x 0) :=
          mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _)
            (mul_nonneg (Real.exp_pos _).le hx)
        _ = _ := by rw [Finset.sum_range_succ, ← mul_assoc, ← Real.exp_add, add_comm (a m)]
  exact (hpartial j).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hs.sum_le_tsum (Finset.range j) (fun n _ => ha n))) hx)

end SigmaModel.DelRefinementEstimates
