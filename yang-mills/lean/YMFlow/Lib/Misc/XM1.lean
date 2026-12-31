module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# YMFlow.Lib.Misc.XM1

Library subject `Misc`: one declaration for each group of copies
found in the M2 proofs. Sources:

- `YMFlow.M2.Proofs.TheoremF.zpow_neg_succ` (TheoremF; the proof of `CovExp.zpow_err`, CovExp)
-/

public section

namespace YMFlow.Lib.Misc

/-- `b ^ (-(q + 1)) = (b⁻¹) ^ (q + 1)`. -/
theorem zpow_neg_succ (b : ℝ) (q : ℕ) : b ^ (-((q : ℤ) + 1)) = b⁻¹ ^ (q + 1) := by
  rw [zpow_neg, inv_pow, ← zpow_natCast b (q + 1)]
  push_cast
  rfl

end YMFlow.Lib.Misc
