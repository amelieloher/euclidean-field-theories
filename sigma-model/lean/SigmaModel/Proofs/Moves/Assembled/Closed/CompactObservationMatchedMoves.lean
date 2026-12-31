module

public import SigmaModel.Proofs.Compact.Margins.Running
public import SigmaModel.Proofs.Moves.Assembled.CompactObservationMatchedMoves
public import SigmaModel.Proofs.Moves.ObservationSelectors.Proof
public import SigmaModel.Proofs.Moves.RatioJets.Ratio
public import SigmaModel.Proofs.Moves.SelectorNormal.Proof
public import SigmaModel.Proofs.Moves.SupportedCounts.Closed.CompactSupportedCounts

/-! `CompactObservationMatchedMoves.Stmt`: the inputs of `CompactObservationMatchedMoves.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactObservationMatchedMoves.Stmt` without open inputs. -/
theorem CompactObservationMatchedMoves.proof : CompactObservationMatchedMoves.Stmt :=
  CompactObservationMatchedMoves.proof_of
    SigmaModel.CompactSelectorNormalization.proof
    SigmaModel.CompactPassRatioJets.proof
    SigmaModel.CompactSupportedCounts.proof
    SigmaModel.CompactRunningMeans.proof
    SigmaModel.CompactObservationSelectors.proof

end SigmaModel
