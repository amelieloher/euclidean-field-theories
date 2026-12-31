module

public import SigmaModel.Proofs.Ends.Assembled.Closed.CompactTerminalReplacementSelectors
public import SigmaModel.Proofs.Moves.Assembled.CompactTerminalReplacementMoves
public import SigmaModel.Proofs.Moves.EndCounts.Closed.CompactTerminalCounts
public import SigmaModel.Proofs.Moves.RatioJets.Endpoint
public import SigmaModel.Proofs.Moves.SelectorNormal.Proof

/-! `CompactTerminalReplacementMoves.Stmt`: the inputs of `CompactTerminalReplacementMoves.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactTerminalReplacementMoves.Stmt` without open inputs. -/
theorem CompactTerminalReplacementMoves.proof : CompactTerminalReplacementMoves.Stmt :=
  CompactTerminalReplacementMoves.proof_of
    SigmaModel.CompactSelectorNormalization.proof
    SigmaModel.CompactEndpointPasses.proof
    SigmaModel.CompactTerminalCounts.proof
    SigmaModel.CompactTerminalReplacementSelectors.proof

end SigmaModel
