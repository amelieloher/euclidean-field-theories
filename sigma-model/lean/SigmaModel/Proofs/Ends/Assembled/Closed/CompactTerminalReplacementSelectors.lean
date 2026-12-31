module

public import SigmaModel.Proofs.Ends.Assembled.Closed.CompactReplacementAvailability
public import SigmaModel.Proofs.Ends.Assembled.CompactTerminalReplacementSelectors
public import SigmaModel.Proofs.Ends.SquareReplacement.Proof
public import SigmaModel.Proofs.Ends.Weights.Proof

/-! `CompactTerminalReplacementSelectors.Stmt`: the inputs of `CompactTerminalReplacementSelectors.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactTerminalReplacementSelectors.Stmt` without open inputs. -/
theorem CompactTerminalReplacementSelectors.proof : CompactTerminalReplacementSelectors.Stmt :=
  CompactTerminalReplacementSelectors.proof_of
    SigmaModel.CompactReplacementAvailability.proof
    SigmaModel.CompactReplacementWeights.proof
    SigmaModel.CompactSquareReplacement.proof

end SigmaModel
