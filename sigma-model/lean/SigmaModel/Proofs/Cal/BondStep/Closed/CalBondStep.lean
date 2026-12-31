module

public import SigmaModel.Proofs.Cal.BondStep.Proof
public import SigmaModel.Proofs.Stiff.Inverse.Proof

/-! `CalBondStep.Stmt`: the inputs of `CalBondStep.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalBondStep.Stmt` without open inputs. -/
theorem CalBondStep.proof : CalBondStep.Stmt :=
  CalBondStep.proof_of
    SigmaModel.ConditionalInverse.proof

end SigmaModel
