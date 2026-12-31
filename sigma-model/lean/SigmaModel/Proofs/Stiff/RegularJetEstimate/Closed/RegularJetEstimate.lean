module

public import SigmaModel.Proofs.Stiff.Assembled.Closed.RegularScaledTaylor
public import SigmaModel.Proofs.Stiff.Inverse.Proof
public import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Closed.RegularFreeEnergy
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Main
public import SigmaModel.Proofs.Stiff.RegularJets.Closed.RegularDerivatives

/-! `RegularJetEstimate.Stmt`: the inputs of `RegularJetEstimate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularJetEstimate.Stmt` without open inputs. -/
theorem RegularJetEstimate.proof : RegularJetEstimate.Stmt :=
  RegularJetEstimate.proof_of
    SigmaModel.RegularFreeEnergy.proof
    SigmaModel.RegularScaledTaylor.proof
    SigmaModel.RegularDerivatives.proof
    SigmaModel.ConditionalInverse.proof

end SigmaModel
