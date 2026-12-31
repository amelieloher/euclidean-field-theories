module

public import SigmaModel.Proofs.Cal.Closed.CalFailureCount
public import SigmaModel.Proofs.Cal.ManyBound.Proof

/-! `CalManyBound.Stmt`: the inputs of `CalManyBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalManyBound.Stmt` without open inputs. -/
theorem CalManyBound.proof : CalManyBound.Stmt :=
  CalManyBound.proof_of
    SigmaModel.CalFailureCount.proof

end SigmaModel
