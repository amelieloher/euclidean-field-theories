module

public import SigmaModel.Statements.Moves.EndpointAssembly

/-!
# CompactObservationReplacementMoves from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Compact

open MeasureTheory SigmaModel.Compact
open scoped ContDiff in

/-- `CompactObservationReplacementMoves` from its parts. -/
theorem _root_.SigmaModel.CompactObservationReplacementMoves.proof_of
    (hnorm : CompactSelectorNormalization.Stmt) (hjets : CompactPassRatioJets.Stmt)
    (hcount : CompactSupportedCounts.Stmt) (hmeans : CompactRunningMeans.Stmt)
    (hsel : CompactReplacementSelectors.Stmt) : CompactObservationReplacementMoves.Stmt :=
  observationReplacementMoves hnorm hjets hcount hmeans hsel

end SigmaModel.Compact
