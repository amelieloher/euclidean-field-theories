module

public import SigmaModel.Statements.Step.Users

/-! # CountCommonDensity (L6763–L6764, L6859–L6927)
The common density prefix follows from the real step theorem and the initial
strength bound for the grid depth.
-/

public section

namespace SigmaModel

theorem CountCommonDensity.proof_of (hStep : Step.Stmt) (hGrid : GridStrength.Stmt) :
    CountCommonDensity.Stmt :=
  countCommonDensity hStep hGrid

end SigmaModel
