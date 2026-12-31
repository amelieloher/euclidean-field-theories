module

public import SigmaModel.Proofs.Del.ResidualBridge.Main
public import SigmaModel.Proofs.Stiff.Inverse.Proof

/-! `DelResidualBridge.Stmt`: the inputs of `DelResidualBridge.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelResidualBridge.Stmt` without open inputs. -/
theorem DelResidualBridge.proof : DelResidualBridge.Stmt :=
  DelResidualBridge.proof_of
    SigmaModel.ConditionalInverse.proof

end SigmaModel
