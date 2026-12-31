module

public import SigmaModel.Proofs.JoinCont.Assembled.Closed.JoinContPotentialWalk
public import SigmaModel.Proofs.JoinCont.Port.One.Closed.JoinContCollarCost
public import SigmaModel.Proofs.JoinCont.Port.One.Ring
public import SigmaModel.Proofs.JoinCont.Port.Three.Closed.JoinContCrudeParameters

/-! `JoinContCrudeRing.Stmt`: the inputs of `JoinContCrudeRing.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContCrudeRing.Stmt` without open inputs. -/
theorem JoinContCrudeRing.proof : JoinContCrudeRing.Stmt :=
  JoinContCrudeRing.proof_of
    SigmaModel.JoinContCollarCost.proof
    SigmaModel.JoinContCrudeParameters.proof
    SigmaModel.JoinContPotentialWalk.proof

end SigmaModel
