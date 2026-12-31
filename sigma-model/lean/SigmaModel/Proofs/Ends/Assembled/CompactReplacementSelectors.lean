module

public import SigmaModel.Proofs.Ends.Observation

/-! The registered name of `replacementSelectors_of_pieces`. -/

public section

namespace SigmaModel

theorem CompactReplacementSelectors.proof_of
    (h0 : CompactReplacementAvailability.Stmt)
    (h1 : CompactReplacementWeights.Stmt)
    (h2 : CompactObservedReplacement.Stmt)
    (h3 : CompactNoiseCandidate.Stmt)
    (h4 : CompactFineMatch.Stmt) :
    CompactReplacementSelectors.Stmt :=
  replacementSelectors_of_pieces
    h0 h1 h2 h3 h4

end SigmaModel
