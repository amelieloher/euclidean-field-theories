module

public import SigmaModel.Proofs.Exp.TorusGeometry.Proof
public import SigmaModel.Proofs.Exp.TorusWeights.Proof
public import SigmaModel.Proofs.Step.SmoothSinglesAgreement.Proof

/-! `SmoothSinglesAgreement.Stmt`: the inputs of `SmoothSinglesAgreement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SmoothSinglesAgreement.Stmt` without open inputs. -/
theorem SmoothSinglesAgreement.proof : SmoothSinglesAgreement.Stmt :=
  SmoothSinglesAgreement.proof_of
    SigmaModel.TorusSelectionGeometry.proof
    SigmaModel.TorusSelectionIntegral.proof

end SigmaModel
