module

public import SigmaModel.Proofs.Exp.TorusWeights.Proof
public import SigmaModel.Proofs.Step.Contraction.Proof
public import SigmaModel.Proofs.Step.Orbit.Jets

/-! `Contract.Stmt`: the inputs of `Contract.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `Contract.Stmt` without open inputs. -/
theorem Contract.proof : Contract.Stmt :=
  Contract.proof_of
    SigmaModel.MovedOrbitJets.proof
    SigmaModel.TorusSelectionIntegral.proof

end SigmaModel
