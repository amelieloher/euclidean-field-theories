module

public import SigmaModel.Proofs.JoinCont.Assembled.JoinContDeleteFamily
public import SigmaModel.Proofs.JoinCont.DeleteOne.Proof

/-! `JoinContDeleteFamily.Stmt`: the inputs of `JoinContDeleteFamily.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContDeleteFamily.Stmt` without open inputs. -/
theorem JoinContDeleteFamily.proof : JoinContDeleteFamily.Stmt :=
  JoinContDeleteFamily.proof_of
    SigmaModel.JoinContDeleteOne.proof

end SigmaModel
