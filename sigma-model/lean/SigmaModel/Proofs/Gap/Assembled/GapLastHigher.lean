module

public import SigmaModel.Statements.Gap.LastParts

/-!
# GapLastHigher from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff
open Gap Compact Hist Grad Stiff Del

/-- `GapLastHigher` from its parts. -/
theorem GapLastHigher.proof_of (var : GapFinalVariance.Stmt) (removal : DelTerminalRemoval.Stmt)
    (pair : GapResamplePair.Stmt) (grad : GapFinalGradient.Stmt)
    (path : GapTerminalPathEstimate.Stmt) (geom : GapVertexGeometry.Stmt)
    (smooth : GapFinalSmooth.Stmt) : GapLastHigher.Stmt :=
  assembleGapLastHigher var removal pair grad path geom smooth

end SigmaModel
