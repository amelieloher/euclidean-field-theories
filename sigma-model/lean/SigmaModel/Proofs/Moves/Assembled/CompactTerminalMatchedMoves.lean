module

public import SigmaModel.Statements.Moves.EndpointAssembly

/-!
# CompactTerminalMatchedMoves from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Compact

open MeasureTheory SigmaModel.Compact
open scoped ContDiff in

/-- `CompactTerminalMatchedMoves` from its parts. -/
theorem _root_.SigmaModel.CompactTerminalMatchedMoves.proof_of
    (hnorm : CompactSelectorNormalization.Stmt) (hpass : CompactEndpointPasses.Stmt)
    (hcount : CompactTerminalCounts.Stmt) (hsel : CompactTerminalSelectors.Stmt) :
    CompactTerminalMatchedMoves.Stmt :=
  terminalMatchedMoves hnorm hpass hcount hsel

end SigmaModel.Compact
