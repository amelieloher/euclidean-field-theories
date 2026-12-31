module

public import SigmaModel.Proofs.Stiff.ClockEndFamilies.Proof
public import SigmaModel.Proofs.Stiff.ScalarHessianMatrix.Proof
public import SigmaModel.Proofs.Stiff.StepRegularEnergy.Proof

/-! `ClockEndFamilies.Stmt`: the inputs of `ClockEndFamilies.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ClockEndFamilies.Stmt` without open inputs. -/
theorem ClockEndFamilies.proof : ClockEndFamilies.Stmt :=
  ClockEndFamilies.proof_of
    SigmaModel.ScalarHessianMatrix.proof
    SigmaModel.StepRegularEnergy.proof

end SigmaModel
