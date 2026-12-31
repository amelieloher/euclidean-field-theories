module

public import SigmaModel.Statements.Gap.LastParts

/-!
# GapLastThree from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff
open Gap Compact Hist Grad Stiff Del

/-- `GapLastThree` from its parts. -/
theorem GapLastThree.proof_of (var : GapFinalVariance.Stmt) (removal : DelTerminalRemoval.Stmt)
    (pair : GapResamplePair.Stmt) (three : GapThreePair.Stmt) (geom : GapVertexGeometry.Stmt)
    (smooth : GapFinalSmooth.Stmt) : GapLastThree.Stmt :=
  assembleGapLastThree var removal pair three geom smooth

end SigmaModel
