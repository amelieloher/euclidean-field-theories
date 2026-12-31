module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalScalarControlled
public import SigmaModel.Proofs.Cal.Closed.CalBonds
public import SigmaModel.Proofs.Cal.ScalarMoments.Moments

/-! `CalScalarMoments.Stmt`: the inputs of `CalScalarMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarMoments.Stmt` without open inputs. -/
theorem CalScalarMoments.proof : CalScalarMoments.Stmt :=
  CalScalarMoments.proof_of
    SigmaModel.CalScalarControlled.proof
    SigmaModel.CalBonds.proof

end SigmaModel
