module

public import SigmaModel.Proofs.Cal.Assembled.CalScalarControlled
public import SigmaModel.Proofs.Cal.Assembled.Closed.CalScalarProduct
public import SigmaModel.Proofs.Cal.MeanStep.Closed.CalRatioBound
public import SigmaModel.Proofs.Cal.ScalarRelative.Closed.CalScalarRelative
public import SigmaModel.Proofs.Cal.WeightedAverage.Scaling

/-! `CalScalarControlled.Stmt`: the inputs of `CalScalarControlled.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarControlled.Stmt` without open inputs. -/
theorem CalScalarControlled.proof : CalScalarControlled.Stmt :=
  CalScalarControlled.proof_of
    SigmaModel.CalRatioBound.proof
    SigmaModel.CalScalarRelative.proof
    SigmaModel.CalScalarProduct.proof
    SigmaModel.CalScalarScaling.proof

end SigmaModel
