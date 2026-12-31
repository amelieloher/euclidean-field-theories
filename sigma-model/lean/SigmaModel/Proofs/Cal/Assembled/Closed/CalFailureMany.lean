module

public import SigmaModel.Proofs.Cal.Assembled.CalFailureMany
public import SigmaModel.Proofs.Cal.ManyBound.Closed.CalManyBound
public import SigmaModel.Proofs.Cal.Simulator.Proof
public import SigmaModel.Proofs.Cal.Spread.Proof

/-! `CalFailureMany.Stmt`: the inputs of `CalFailureMany.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalFailureMany.Stmt` without open inputs. -/
theorem CalFailureMany.proof : CalFailureMany.Stmt :=
  CalFailureMany.proof_of
    SigmaModel.CalSimulator.proof
    SigmaModel.CalSpread.proof
    SigmaModel.CalManyBound.proof

end SigmaModel
