module

public import SigmaModel.Proofs.JoinCont.Assembled.Closed.JoinContPotentialWalk
public import SigmaModel.Proofs.JoinCont.Port.One.Closed.JoinContCollarCost
public import SigmaModel.Proofs.JoinCont.Port.One.Ring
public import SigmaModel.Proofs.JoinCont.Port.Three.Closed.JoinContRingParameters

/-! `JoinContRingOrRelease.Stmt`: the inputs of `JoinContRingOrRelease.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContRingOrRelease.Stmt` without open inputs. -/
theorem JoinContRingOrRelease.proof : JoinContRingOrRelease.Stmt :=
  JoinContRingOrRelease.proof_of
    SigmaModel.JoinContCollarCost.proof
    SigmaModel.JoinContRingParameters.proof
    SigmaModel.JoinContPotentialWalk.proof

end SigmaModel
