module

public import SigmaModel.Statements.Moves.InitialAssembly

/-!
# CompactInitialMatchedMoves from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory SigmaModel.Compact

/-- `CompactInitialMatchedMoves` from its parts. -/
theorem CompactInitialMatchedMoves.proof_of
    (hnorm : CompactSelectorNormalization.Stmt) (hpass : CompactEndpointPasses.Stmt)
    (hcount : CompactInitialCounts.Stmt) (hsel : CompactInitialSelectors.Stmt)
    (hselecting : CompactInitialSelecting.Stmt) :
    CompactInitialMatchedMoves.Stmt :=
  initialMatchedMoves hnorm hpass hcount hsel hselecting

end SigmaModel
