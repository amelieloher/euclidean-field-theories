module

public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.Misc.Misc06

/-!
# YMFlow.Lib.Misc.XT1

Library subject `Misc`: a declaration held by two M3 proofs, copied here from one of them unchanged except for its
namespace. Sources:

- `YMFlow.M3.Proofs.Compare.Gs` (`gs_perp_le`, the canonical copy)
- `YMFlow.M3.Proofs.Reduction.Mc` (`perpV_le`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

/-- The rotated vector `Ωx` has entries bounded by the Euclidean norm of `x`. -/
theorem gs_perp_le (x : Dir → ℝ) (i : Dir) : |perpV x i| ≤ enorm4 x := by
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
  fin_cases i <;> simp [perpV, OmegaM, Matrix.mulVec, dotProduct, Lib.Misc.abs_le_enorm4, h0]

end YMFlow.Lib.Misc
