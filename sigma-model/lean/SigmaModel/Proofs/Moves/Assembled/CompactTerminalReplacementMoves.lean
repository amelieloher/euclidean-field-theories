module

public import SigmaModel.Statements.Moves.EndpointAssembly

/-!
# CompactTerminalReplacementMoves from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Compact

open MeasureTheory SigmaModel.Compact
open scoped ContDiff in

/-- `CompactTerminalReplacementMoves` from its parts. -/
theorem _root_.SigmaModel.CompactTerminalReplacementMoves.proof_of
    (hnorm : CompactSelectorNormalization.Stmt) (hpass : CompactEndpointPasses.Stmt)
    (hcount : CompactTerminalCounts.Stmt) (hsel : CompactTerminalReplacementSelectors.Stmt) :
    CompactTerminalReplacementMoves.Stmt :=
  terminalReplacementMoves hnorm hpass hcount hsel

end SigmaModel.Compact
