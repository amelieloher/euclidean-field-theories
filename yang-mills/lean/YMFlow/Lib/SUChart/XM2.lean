module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Taylor.Taylor05

/-!
# YMFlow.Lib.SUChart.XM2

Library subject `SUChart`: one declaration for each group of copies found among the M2
proofs. Sources:

- `YMFlow.M2.Proofs.BlockSymbols.anti_triple` (BlockSymbols/Second)
-/

public section

noncomputable section

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.M2
open scoped Matrix

variable {N : ℕ}

/-- The block matrix `adTriple X b` is antisymmetric. -/
theorem anti_triple (X : Lie N) (b : ℕ) : (adTriple X b).transpose = -adTriple X b :=
  YMFlow.Lib.Misc.adS_anti (YMFlow.Lib.Taylor.adFree_transpose X b)
    (YMFlow.Lib.Misc.adS_anti (YMFlow.Lib.Taylor.adInt_transpose X b) (YMFlow.Lib.Taylor.adCell_transpose X 1))

end YMFlow.Lib.SUChart
