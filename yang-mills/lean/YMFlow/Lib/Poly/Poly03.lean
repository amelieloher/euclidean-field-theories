module

public import YMFlow.M3.Statements.Frames

/-!
# YMFlow.Lib.Poly.Poly03

Library subject `Poly`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Extension.Bracket`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Poly

open Complex

lemma norm_le_enorm4 (k : Dir → ℝ) : ‖k‖ ≤ enorm4 k := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  unfold esq
  exact Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma esq_le (k : Dir → ℝ) : esq k ≤ 4 * ‖k‖ ^ 2 := by
  unfold esq
  calc ∑ i, k i ^ 2 ≤ ∑ _i : Dir, ‖k‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := norm_le_pi_norm k i
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = 4 * ‖k‖ ^ 2 := by simp

lemma enorm4_le (k : Dir → ℝ) : enorm4 k ≤ 2 * ‖k‖ := by
  unfold enorm4
  rw [show 2 * ‖k‖ = Real.sqrt (4 * ‖k‖ ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (esq_le k)

end YMFlow.Lib.Poly
