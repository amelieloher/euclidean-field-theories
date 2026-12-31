module

public import SigmaModel.Proofs.Del.ResidualBridge.Closed.DelResidualBridge
public import SigmaModel.Proofs.Gap.ChainResidual
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional

/-! `GapChainResidual.Stmt`: the inputs of `GapChainResidual.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapChainResidual.Stmt` without open inputs. -/
theorem GapChainResidual.proof : GapChainResidual.Stmt :=
  GapChainResidual.proof_of
    SigmaModel.ChainConditional.proof
    SigmaModel.DelResidualBridge.proof

end SigmaModel
