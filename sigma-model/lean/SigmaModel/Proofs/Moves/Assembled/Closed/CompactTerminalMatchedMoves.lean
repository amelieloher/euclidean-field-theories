module

public import SigmaModel.Proofs.Moves.Assembled.CompactTerminalMatchedMoves
public import SigmaModel.Proofs.Moves.EndCounts.Closed.CompactTerminalCounts
public import SigmaModel.Proofs.Moves.RatioJets.Endpoint
public import SigmaModel.Proofs.Moves.SelectorNormal.Proof
public import SigmaModel.Proofs.Moves.TerminalSelectors.Main

/-! `CompactTerminalMatchedMoves.Stmt`: the inputs of `CompactTerminalMatchedMoves.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactTerminalMatchedMoves.Stmt` without open inputs. -/
theorem CompactTerminalMatchedMoves.proof : CompactTerminalMatchedMoves.Stmt :=
  CompactTerminalMatchedMoves.proof_of
    SigmaModel.CompactSelectorNormalization.proof
    SigmaModel.CompactEndpointPasses.proof
    SigmaModel.CompactTerminalCounts.proof
    SigmaModel.CompactTerminalSelectors.proof

end SigmaModel
