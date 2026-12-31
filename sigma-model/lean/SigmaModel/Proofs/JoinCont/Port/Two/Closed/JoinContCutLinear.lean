module

public import SigmaModel.Proofs.JoinCont.CutTail.Closed.JoinContCutTail
public import SigmaModel.Proofs.JoinCont.Port.Two.CutLinear
public import SigmaModel.Proofs.JoinCont.ReplaceLinear.Proof

/-! `JoinContCutLinear.Stmt`: the inputs of `JoinContCutLinear.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContCutLinear.Stmt` without open inputs. -/
theorem JoinContCutLinear.proof : JoinContCutLinear.Stmt :=
  JoinContCutLinear.proof_of
    SigmaModel.JoinContCutTail.proof
    SigmaModel.JoinContReplaceLinear.proof

end SigmaModel
