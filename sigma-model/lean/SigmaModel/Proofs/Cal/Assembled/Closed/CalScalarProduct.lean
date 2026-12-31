module

public import SigmaModel.Proofs.Cal.Assembled.CalScalarProduct
public import SigmaModel.Proofs.Cal.DeepNorm.Closed.CalDeepNorm
public import SigmaModel.Proofs.Cal.MeanNorm.Proof
public import SigmaModel.Proofs.Cal.ProductLag.Proof

/-! `CalScalarProduct.Stmt`: the inputs of `CalScalarProduct.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarProduct.Stmt` without open inputs. -/
theorem CalScalarProduct.proof : CalScalarProduct.Stmt :=
  CalScalarProduct.proof_of
    SigmaModel.CalProductLag.proof
    SigmaModel.CalDeepNorm.proof
    SigmaModel.CalMeanNorm.proof

end SigmaModel
