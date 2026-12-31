module

public import SigmaModel.Statements.Moves.ObservationAssembly

/-!
# CompactObservationMatchedMoves from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Compact

open MeasureTheory SigmaModel.Compact

/-- `CompactObservationMatchedMoves` from its parts. -/
theorem _root_.SigmaModel.CompactObservationMatchedMoves.proof_of
    (hnorm : CompactSelectorNormalization.Stmt) (hjets : CompactPassRatioJets.Stmt)
    (hcount : CompactSupportedCounts.Stmt) (hmeans : CompactRunningMeans.Stmt)
    (hsel : CompactObservationSelectors.Stmt) : CompactObservationMatchedMoves.Stmt :=
  observationMatchedMoves hnorm hjets hcount hmeans hsel

end SigmaModel.Compact
