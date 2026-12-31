module

public import SigmaModel.Statements.Stiff.Assembly

/-!
# CompactStiffness from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff

/-- `CompactStiffness` from its parts. -/
theorem CompactStiffness.proof_of (exit : CompactClockExit.Stmt)
    (hc : CompactClockConstruction.Stmt) : CompactStiffness.Stmt :=
  compactStiffness_of exit hc

end SigmaModel
