module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalRestrictedForward
public import SigmaModel.Proofs.Cal.EntropyTransfer.Chord

/-! `CalEntropyChordTransfer.Stmt`: the inputs of `CalEntropyChordTransfer.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalEntropyChordTransfer.Stmt` without open inputs. -/
theorem CalEntropyChordTransfer.proof : CalEntropyChordTransfer.Stmt :=
  CalEntropyChordTransfer.proof_of
    SigmaModel.CalRestrictedForward.proof

end SigmaModel
