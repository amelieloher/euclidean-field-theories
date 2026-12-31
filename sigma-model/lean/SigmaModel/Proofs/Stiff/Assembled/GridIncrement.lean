module

public import SigmaModel.Statements.Stiff.GridAssembly

/-!
# GridIncrement from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

/-- `GridIncrement` from its parts. -/
theorem GridIncrement.proof_of (hprofile : CompactPassProfileExists.Stmt) (h : GluedIncrement.Stmt) :
    GridIncrement.Stmt :=
  gridIncrement_of hprofile h

end SigmaModel
