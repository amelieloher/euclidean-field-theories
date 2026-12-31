module

public import SigmaModel.Proofs.Exp.Components.Closed.SelectionsLocal
public import SigmaModel.Proofs.Exp.CoverChanges.ExpLog
public import SigmaModel.Proofs.Exp.Integral.Closed.SelectionBound
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.LogCover.Closed.LogBounds
public import SigmaModel.Proofs.Exp.ProductIdentity.Closed.ProductIdentity

/-! `ExpLog.Stmt`: the inputs of `ExpLog.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ExpLog.Stmt` without open inputs. -/
theorem ExpLog.proof : ExpLog.Stmt :=
  ExpLog.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.SelectionsLocal.proof
    SigmaModel.ProductIdentity.proof
    SigmaModel.SelectionBound.proof
    SigmaModel.LogBounds.proof

end SigmaModel
