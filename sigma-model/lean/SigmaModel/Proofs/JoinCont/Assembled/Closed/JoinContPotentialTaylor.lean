module

public import SigmaModel.Proofs.JoinCont.Assembled.Closed.JoinContEnergyMean
public import SigmaModel.Proofs.JoinCont.Assembled.Closed.JoinContTraceMean
public import SigmaModel.Proofs.JoinCont.Assembled.JoinContPotentialTaylor
public import SigmaModel.Proofs.JoinCont.Port.Three.Step

/-! `JoinContPotentialTaylor.Stmt`: the inputs of `JoinContPotentialTaylor.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContPotentialTaylor.Stmt` without open inputs. -/
theorem JoinContPotentialTaylor.proof : JoinContPotentialTaylor.Stmt :=
  JoinContPotentialTaylor.proof_of
    SigmaModel.JoinContStepRegular.proof
    SigmaModel.JoinContEnergyMean.proof
    SigmaModel.JoinContTraceMean.proof
    SigmaModel.JoinContWeightMean.proof

end SigmaModel
