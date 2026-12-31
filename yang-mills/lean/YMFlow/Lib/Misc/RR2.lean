module

public import YMFlow.Paper.Defs.HS

/-!
# YMFlow.Lib.Misc.RR2

Library subject `Misc`: a shared declaration,
copied here unchanged except for its namespace. Source:

- `YMFlow.M456.Proofs.CgmMatrix.Chain` (`matOpNorm_le`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

/-- The operator norm of a square matrix is at most the sum of its entries. -/
theorem matOpNorm_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    matOpNorm M ≤ ∑ a, ∑ b, |M a b| := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun x => ?_
  set y := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M x with hy
  have hya : ∀ a, y a = ∑ b, M a b * x b := fun a => by
    rw [hy]; exact congrFun (Matrix.ofLp_toEuclideanCLM M x) a
  have hx : ∀ b, |x b| ≤ ‖x‖ := fun b => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x b
  have h1 : ‖y‖ ≤ ∑ a, |y a| := by
    have e : y = ∑ a, EuclideanSpace.single a (y a) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    calc ‖y‖ = ‖∑ a, EuclideanSpace.single a (y a)‖ := by rw [← e]
      _ ≤ ∑ a, ‖EuclideanSpace.single a (y a)‖ := norm_sum_le _ _
      _ = _ := by simp
  refine h1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [hya, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx b) (abs_nonneg _)

end YMFlow.Lib.Misc
