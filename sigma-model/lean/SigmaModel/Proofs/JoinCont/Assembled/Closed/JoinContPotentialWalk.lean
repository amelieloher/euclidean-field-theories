module

public import SigmaModel.Proofs.Join.Walk.Greedy
public import SigmaModel.Proofs.JoinCont.Assembled.Closed.JoinContEnergyMean
public import SigmaModel.Proofs.JoinCont.Assembled.Closed.JoinContPotentialTaylor
public import SigmaModel.Proofs.JoinCont.Assembled.JoinContPotentialWalk
public import SigmaModel.Proofs.JoinCont.Port.Three.Step

/-! `JoinContPotentialWalk.Stmt`: the inputs of `JoinContPotentialWalk.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContPotentialWalk.Stmt` without open inputs. -/
theorem JoinContPotentialWalk.proof : JoinContPotentialWalk.Stmt :=
  JoinContPotentialWalk.proof_of
    SigmaModel.JoinGreedyWalk.proof
    SigmaModel.JoinContStepRegular.proof
    SigmaModel.JoinContEnergyMean.proof
    SigmaModel.JoinContPotentialTaylor.proof

end SigmaModel
