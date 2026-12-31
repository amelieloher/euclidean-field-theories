module

public import SigmaModel.Proofs.JoinCont.Assembled.JoinContEnergyMean
public import SigmaModel.Proofs.JoinCont.Port.Three.Step
public import SigmaModel.Proofs.JoinCont.Taylor.Proof
public import SigmaModel.Proofs.JoinCont.Variation.Proof

/-! `JoinContEnergyMean.Stmt`: the inputs of `JoinContEnergyMean.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContEnergyMean.Stmt` without open inputs. -/
theorem JoinContEnergyMean.proof : JoinContEnergyMean.Stmt :=
  JoinContEnergyMean.proof_of
    SigmaModel.JoinContStepRegular.proof
    SigmaModel.JoinContVariation.proof
    SigmaModel.JoinContTaylor.proof

end SigmaModel
