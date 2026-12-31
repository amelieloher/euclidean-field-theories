module

public import SigmaModel.Proofs.Stiff.ClockCentres.Proof
public import SigmaModel.Proofs.Stiff.ScalarHessianMatrix.Proof
public import SigmaModel.Proofs.Stiff.StepRegularEnergy.Proof

/-! `ClockCentres.Stmt`: the inputs of `ClockCentres.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ClockCentres.Stmt` without open inputs. -/
theorem ClockCentres.proof : ClockCentres.Stmt :=
  ClockCentres.proof_of
    SigmaModel.ScalarHessianMatrix.proof
    SigmaModel.StepRegularEnergy.proof

end SigmaModel
