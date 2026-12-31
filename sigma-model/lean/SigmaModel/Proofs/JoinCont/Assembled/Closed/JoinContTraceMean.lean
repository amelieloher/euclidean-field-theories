module

public import SigmaModel.Proofs.Join.StepTaylor.Taylor
public import SigmaModel.Proofs.Join.Variation.Defect
public import SigmaModel.Proofs.JoinCont.Assembled.JoinContTraceMean
public import SigmaModel.Proofs.JoinCont.Port.Three.Step
public import SigmaModel.Proofs.JoinCont.Taylor.Proof
public import SigmaModel.Proofs.JoinCont.Variation.Proof

/-! `JoinContTraceMean.Stmt`: the inputs of `JoinContTraceMean.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContTraceMean.Stmt` without open inputs. -/
theorem JoinContTraceMean.proof : JoinContTraceMean.Stmt :=
  JoinContTraceMean.proof_of
    SigmaModel.JoinContStepRegular.proof
    SigmaModel.JoinContVariation.proof
    SigmaModel.JoinContTaylor.proof
    SigmaModel.JoinDefectVariation.proof
    SigmaModel.JoinStepTaylor.proof

end SigmaModel
