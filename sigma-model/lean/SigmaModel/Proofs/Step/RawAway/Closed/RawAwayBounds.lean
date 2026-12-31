module

public import SigmaModel.Proofs.Exp.Components.Closed.SelectionsLocal
public import SigmaModel.Proofs.Exp.Integral.Closed.SelectionBound
public import SigmaModel.Proofs.Step.RawAway.Proof

/-! `RawAwayBounds.Stmt`: the inputs of `RawAwayBounds.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RawAwayBounds.Stmt` without open inputs. -/
theorem RawAwayBounds.proof : RawAwayBounds.Stmt :=
  RawAwayBounds.proof_of
    SigmaModel.SelectionsLocal.proof
    SigmaModel.SelectionBound.proof

end SigmaModel
