module

public import SigmaModel.Proofs.JoinCont.Assembled.Closed.JoinContDeleteFamily
public import SigmaModel.Proofs.JoinCont.InteriorEscape.Closed.JoinContInteriorEscape
public import SigmaModel.Proofs.JoinCont.Port.Two.Closed.JoinContCutLinear
public import SigmaModel.Proofs.JoinCont.Port.Two.Contract
public import SigmaModel.Proofs.JoinCont.RoundLinear.Final

/-! `JoinContContract.Stmt`: the inputs of `JoinContContract.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContContract.Stmt` without open inputs. -/
theorem JoinContContract.proof : JoinContContract.Stmt :=
  JoinContContract.proof_of
    SigmaModel.JoinContInteriorEscape.proof
    SigmaModel.JoinContCutLinear.proof
    SigmaModel.JoinContRoundLinear.proof
    SigmaModel.JoinContDeleteFamily.proof

end SigmaModel
