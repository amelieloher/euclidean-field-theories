module

public import SigmaModel.Statements.Count.Chain

/-! # CountCommonIndices (L6891–L6911)
The run geometry supplies all remaining depths, including the fine level zero.
-/

public section

namespace SigmaModel

theorem CountCommonIndices.proof_of (hGeometry : CountRunGeometry.Stmt) :
    CountCommonIndices.Stmt :=
  countCommonIndices_of_geometry hGeometry

end SigmaModel
