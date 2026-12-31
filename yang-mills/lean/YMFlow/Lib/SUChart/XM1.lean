module

public import YMFlow.M1.Defs.GaussPoly

/-!
# YMFlow.Lib.SUChart.XM1

Library subject `SUChart`: one declaration for each group of copies found among the M2
proofs. Sources:

- `YMFlow.M2.Proofs.FixedField.P1.inner_basis_abs_le` (FixedField/P1/Maxwell)
-/

public section

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ}

/-- The inner products of the orthonormal basis of `su(N)` are at most `1` in absolute value. -/
theorem abs_inner_lieBasis_le (a b : LieIdx N) : |inner ℝ (lieBasis N a) (lieBasis N b)| ≤ 1 := by
  have hon := orthonormal_iff_ite.1 (lieBasis N).orthonormal a b
  rw [hon]
  split_ifs <;> simp

end YMFlow.Lib.SUChart
