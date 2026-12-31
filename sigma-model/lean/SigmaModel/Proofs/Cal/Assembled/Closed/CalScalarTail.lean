module

public import SigmaModel.Proofs.Cal.Assembled.CalScalarTail
public import SigmaModel.Proofs.Cal.Assembled.Closed.CalScalarProduct
public import SigmaModel.Proofs.Cal.EndBond
public import SigmaModel.Proofs.Cal.MeanStep.Closed.CalRatioBound
public import SigmaModel.Proofs.Cal.RelativeTail.Closed.CalScalarRelativeTail
public import SigmaModel.Proofs.Cal.ScalarMoments.TailFinish

/-! `CalScalarTail.Stmt`: the inputs of `CalScalarTail.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarTail.Stmt` without open inputs. -/
theorem CalScalarTail.proof : CalScalarTail.Stmt :=
  CalScalarTail.proof_of
    SigmaModel.CalRatioBound.proof
    SigmaModel.CalScalarRelativeTail.proof
    SigmaModel.CalScalarProduct.proof
    SigmaModel.CalEndBondBound.proof
    SigmaModel.CalTailFinish.proof

end SigmaModel
