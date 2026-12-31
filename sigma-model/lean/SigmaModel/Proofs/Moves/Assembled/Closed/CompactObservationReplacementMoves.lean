module

public import SigmaModel.Proofs.Compact.Margins.Running
public import SigmaModel.Proofs.Ends.Assembled.Closed.CompactReplacementSelectors
public import SigmaModel.Proofs.Moves.Assembled.CompactObservationReplacementMoves
public import SigmaModel.Proofs.Moves.RatioJets.Ratio
public import SigmaModel.Proofs.Moves.SelectorNormal.Proof
public import SigmaModel.Proofs.Moves.SupportedCounts.Closed.CompactSupportedCounts

/-! `CompactObservationReplacementMoves.Stmt`: the inputs of `CompactObservationReplacementMoves.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactObservationReplacementMoves.Stmt` without open inputs. -/
theorem CompactObservationReplacementMoves.proof : CompactObservationReplacementMoves.Stmt :=
  CompactObservationReplacementMoves.proof_of
    SigmaModel.CompactSelectorNormalization.proof
    SigmaModel.CompactPassRatioJets.proof
    SigmaModel.CompactSupportedCounts.proof
    SigmaModel.CompactRunningMeans.proof
    SigmaModel.CompactReplacementSelectors.proof

end SigmaModel
