module

public import SigmaModel.Proofs.JoinCont.Port.One.Closed.JoinContCrudeRing
public import SigmaModel.Proofs.JoinCont.Port.Two.Closed.JoinContContract
public import SigmaModel.Proofs.JoinCont.Port.Two.CrudeJoin

/-! `JoinContCrudeJoin.Stmt`: the inputs of `JoinContCrudeJoin.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContCrudeJoin.Stmt` without open inputs. -/
theorem JoinContCrudeJoin.proof : JoinContCrudeJoin.Stmt :=
  JoinContCrudeJoin.proof_of
    SigmaModel.JoinContCrudeRing.proof
    SigmaModel.JoinContContract.proof

end SigmaModel
