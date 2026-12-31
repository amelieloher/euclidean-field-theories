module

public import SigmaModel.Proofs.Gap.ChainScale
public import SigmaModel.Proofs.Grad.Closed.GradChainProduct
public import SigmaModel.Proofs.Grad.Closed.GradChainWeights

/-! `GapChainScale.Stmt`: the inputs of `GapChainScale.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapChainScale.Stmt` without open inputs. -/
theorem GapChainScale.proof : GapChainScale.Stmt :=
  GapChainScale.proof_of
    SigmaModel.GradChainWeights.proof
    SigmaModel.GradChainProduct.proof

end SigmaModel
