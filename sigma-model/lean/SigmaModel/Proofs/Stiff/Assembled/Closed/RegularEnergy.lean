module

public import SigmaModel.Proofs.Stiff.Assembled.Closed.RegularAgreementEstimate
public import SigmaModel.Proofs.Stiff.Assembled.RegularEnergy
public import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Closed.RegularFreeEnergy
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Closed.RegularJetEstimate
public import SigmaModel.Proofs.Stiff.RegularOutput.Proof
public import SigmaModel.Proofs.Stiff.RegularSize.Proof

/-! `RegularEnergy.Stmt`: the inputs of `RegularEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularEnergy.Stmt` without open inputs. -/
theorem RegularEnergy.proof : RegularEnergy.Stmt :=
  RegularEnergy.proof_of
    SigmaModel.RegularOutput.proof
    SigmaModel.RegularFreeEnergy.proof
    SigmaModel.RegularJetEstimate.proof
    SigmaModel.RegularSizeEstimate.proof
    SigmaModel.RegularAgreementEstimate.proof

end SigmaModel
