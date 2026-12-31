module

public import SigmaModel.Proofs.Cal.Assembled.CalEntropyPinsker
public import SigmaModel.Proofs.Cal.Assembled.Closed.CalEntropyReverse
public import SigmaModel.Proofs.Cal.EntropyForward.Closed

/-! `CalEntropyPinsker.Stmt`: the inputs of `CalEntropyPinsker.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalEntropyPinsker.Stmt` without open inputs. -/
theorem CalEntropyPinsker.proof : CalEntropyPinsker.Stmt :=
  CalEntropyPinsker.proof_of
    SigmaModel.CalEntropyForward.proof
    SigmaModel.CalEntropyReverse.proof

end SigmaModel
