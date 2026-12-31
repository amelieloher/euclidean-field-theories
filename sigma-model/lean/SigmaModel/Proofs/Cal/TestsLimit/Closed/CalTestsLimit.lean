module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalScalarTail
public import SigmaModel.Proofs.Cal.ScalarMoments.Closed.CalScalarMoments
public import SigmaModel.Proofs.Cal.TestsLimit.Proof

/-! `CalTestsLimit.Stmt`: the inputs of `CalTestsLimit.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalTestsLimit.Stmt` without open inputs. -/
theorem CalTestsLimit.proof : CalTestsLimit.Stmt :=
  CalTestsLimit.proof_of
    SigmaModel.CalScalarTail.proof
    SigmaModel.CalScalarMoments.proof

end SigmaModel
