module

public import YMFlow.M1.Proofs.Lift.Hvec
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc20

/-!
# Lift: the entry norm of `4 × 4` matrices and elementary bounds on `h(k)` (helper of Lift)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

theorem mnorm_K0_le (k : Dir → ℝ) : mnorm (symbolK0 k) ≤ 2 * hsq k := by
  refine Lib.Misc.mnorm_le (by have := Lib.Misc.hsq_nonneg k; positivity) fun i j => ?_
  have h1 : symbolK0 k i j = (hsq k : ℂ) * (1 : Matrix Dir Dir ℂ) i j - hvec k i * star (hvec k j) := by
    simp [symbolK0, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply]
  rw [h1]
  have h2 : ‖(hsq k : ℂ) * (1 : Matrix Dir Dir ℂ) i j‖ ≤ hsq k := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Lib.Misc.hsq_nonneg k), one_apply]
    split_ifs <;> simp [Lib.Misc.hsq_nonneg k]
  have h3 : ‖hvec k i * star (hvec k j)‖ ≤ hsq k := by
    rw [norm_mul, norm_star]; exact Lib.Misc.norm_hvec_mul_le k i j
  exact (norm_sub_le _ _).trans (by linarith)

end YMFlow.M1.Lift

end
