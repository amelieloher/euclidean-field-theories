module

public import YMFlow.Paper.Defs.HS
public import YMFlow.Lib.Misc.XR3

/-!
# x.rootcomparisons: the operator norm of a matrix

`matOpNorm` is a norm (`matOpNorm_add_le`, `matOpNorm_smul`); its continuity is the library's
`YMFlow.Lib.Misc.continuous_matOpNorm` (`YMFlow.Lib.Misc.XR3`). The bound by the sum of the absolute
entries is the library's `YMFlow.Lib.Misc.matOpNorm_le` (`YMFlow.Lib.Misc.RR2`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matOpNorm_add_le (A B : Matrix ι ι ℝ) : matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  unfold matOpNorm
  rw [map_add]
  exact norm_add_le _ _

theorem matOpNorm_smul (c : ℝ) (A : Matrix ι ι ℝ) : matOpNorm (c • A) = |c| * matOpNorm A := by
  unfold matOpNorm
  rw [map_smul, norm_smul, Real.norm_eq_abs]

theorem matOpNorm_nonneg (A : Matrix ι ι ℝ) : 0 ≤ matOpNorm A := norm_nonneg _

end YMFlow.M456.Proofs.RootComparisons
