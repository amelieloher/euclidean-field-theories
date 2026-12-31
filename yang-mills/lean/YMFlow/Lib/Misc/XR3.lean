module

public import YMFlow.Paper.Defs.HS

/-!
# YMFlow.Lib.Misc.XR3

Library subject `Misc`: a declaration with the same type in two M4–M6 proofs, copied here
unchanged except for its namespace. Source:

- `YMFlow.M456.Proofs.RootComparisons` (`Mat.lean`: `continuous_matOpNorm`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem continuous_matOpNorm : Continuous (matOpNorm : Matrix ι ι ℝ → ℝ) := by
  unfold matOpNorm
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)

end YMFlow.Lib.Misc
