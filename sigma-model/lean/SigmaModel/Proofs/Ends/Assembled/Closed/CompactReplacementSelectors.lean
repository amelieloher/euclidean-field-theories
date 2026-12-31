module

public import SigmaModel.Proofs.Ends.Assembled.Closed.CompactReplacementAvailability
public import SigmaModel.Proofs.Ends.Assembled.CompactReplacementSelectors
public import SigmaModel.Proofs.Ends.ObservedReplacement.Proof
public import SigmaModel.Proofs.Ends.Weights.Proof
public import SigmaModel.Proofs.Moves.FineMatch.Proof
public import SigmaModel.Proofs.Moves.NoiseCandidate.Proof

/-! `CompactReplacementSelectors.Stmt`: the inputs of `CompactReplacementSelectors.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplacementSelectors.Stmt` without open inputs. -/
theorem CompactReplacementSelectors.proof : CompactReplacementSelectors.Stmt :=
  CompactReplacementSelectors.proof_of
    SigmaModel.CompactReplacementAvailability.proof
    SigmaModel.CompactReplacementWeights.proof
    SigmaModel.CompactObservedReplacement.proof
    SigmaModel.CompactNoiseCandidate.proof
    SigmaModel.CompactFineMatch.proof

end SigmaModel
