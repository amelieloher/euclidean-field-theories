module

public import SigmaModel.Proofs.Cal.RelativeTail.Proof
public import SigmaModel.Proofs.Cal.ScalarLong.Closed.CalScalarLong
public import SigmaModel.Proofs.Cal.ScalarRelative.Ratio
public import SigmaModel.Proofs.Cal.Support.Step

/-! `CalScalarRelativeTail.Stmt`: the inputs of `CalScalarRelativeTail.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarRelativeTail.Stmt` without open inputs. -/
theorem CalScalarRelativeTail.proof : CalScalarRelativeTail.Stmt :=
  CalScalarRelativeTail.proof_of
    SigmaModel.CalScalarLong.proof
    SigmaModel.CalProductRatio.proof
    SigmaModel.CalReverseStepSupport.proof

end SigmaModel
