module

public import SigmaModel.Proofs.Grad.ChainClock.Basic
public import SigmaModel.Proofs.Grad.ChainProduct
public import SigmaModel.Proofs.Grad.MultiplierProduct.Result

/-! `GradChainProduct.Stmt`: the inputs of `GradChainProduct.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradChainProduct.Stmt` without open inputs. -/
theorem GradChainProduct.proof : GradChainProduct.Stmt :=
  GradChainProduct.proof_of
    SigmaModel.GradChainClock.proof
    SigmaModel.GradProductResult.proof

end SigmaModel
