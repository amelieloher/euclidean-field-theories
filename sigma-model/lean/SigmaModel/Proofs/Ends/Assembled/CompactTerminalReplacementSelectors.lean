module

public import SigmaModel.Proofs.Ends.Terminal

/-! The registered name of `terminalReplacementSelectors_of_pieces`. -/

public section

namespace SigmaModel

theorem CompactTerminalReplacementSelectors.proof_of
    (h0 : CompactReplacementAvailability.Stmt)
    (h1 : CompactReplacementWeights.Stmt)
    (h2 : CompactSquareReplacement.Stmt) :
    CompactTerminalReplacementSelectors.Stmt :=
  terminalReplacementSelectors_of_pieces
    h0 h1 h2

end SigmaModel
