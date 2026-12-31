module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalEntropyReverse
public import SigmaModel.Proofs.Cal.Assembled.Closed.CalRestrictedForward
public import SigmaModel.Proofs.Cal.EntropyTransfer.Transfer
public import SigmaModel.Proofs.Cal.PosteriorStep.Closed.CalPosteriorStep

/-! `CalEntropyTransfer.Stmt`: the inputs of `CalEntropyTransfer.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalEntropyTransfer.Stmt` without open inputs. -/
theorem CalEntropyTransfer.proof : CalEntropyTransfer.Stmt :=
  CalEntropyTransfer.proof_of
    SigmaModel.CalRestrictedForward.proof
    SigmaModel.CalEntropyReverse.proof
    SigmaModel.CalPosteriorStep.proof

end SigmaModel
