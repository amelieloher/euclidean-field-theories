module

public import SigmaModel.Proofs.Moves.Assembled.CompactInitialMatchedMoves
public import SigmaModel.Proofs.Moves.EndCounts.Initial
public import SigmaModel.Proofs.Moves.InitialSelecting
public import SigmaModel.Proofs.Moves.InitialSelectors.Closed.CompactInitialSelectors
public import SigmaModel.Proofs.Moves.RatioJets.Endpoint
public import SigmaModel.Proofs.Moves.SelectorNormal.Proof

/-! `CompactInitialMatchedMoves.Stmt`: the inputs of `CompactInitialMatchedMoves.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactInitialMatchedMoves.Stmt` without open inputs. -/
theorem CompactInitialMatchedMoves.proof : CompactInitialMatchedMoves.Stmt :=
  CompactInitialMatchedMoves.proof_of
    SigmaModel.CompactSelectorNormalization.proof
    SigmaModel.CompactEndpointPasses.proof
    SigmaModel.CompactInitialCounts.proof
    SigmaModel.CompactInitialSelectors.proof
    SigmaModel.CompactInitialSelecting.proof

end SigmaModel
