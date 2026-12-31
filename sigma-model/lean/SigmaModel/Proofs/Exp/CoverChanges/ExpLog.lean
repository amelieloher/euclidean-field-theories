module

public import SigmaModel.Statements.Exp.Assembly
public import SigmaModel.Proofs.Exp.Logarithm.LogIdentity

/-!
# The disk and ordinary logarithm (L1686–L1694, L6976–L6982)

The conditional assembly of the product identity and the logarithm estimates.
-/

public section

namespace SigmaModel

theorem ExpLogDisk.proof_of (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hP : ProductIdentity.Stmt) (hB : SelectionBound.Stmt)
    (hE : LogBounds.Stmt) : ExpLogDisk.Stmt :=
  expLogDisk hS hL hP hB LogIdentity.proof hE

theorem ExpLog.proof_of (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hP : ProductIdentity.Stmt) (hB : SelectionBound.Stmt)
    (hE : LogBounds.Stmt) : ExpLog.Stmt :=
  expLog hS hL hP hB LogIdentity.proof hE

end SigmaModel
