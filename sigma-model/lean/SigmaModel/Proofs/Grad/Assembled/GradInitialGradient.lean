module

public import SigmaModel.Statements.Grad.InitialGradientAssembly

/-!
# GradInitialGradient from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist SigmaModel.Stiff
open scoped ContDiff ENNReal

/-- `GradInitialGradient` from its parts. -/
theorem GradInitialGradient.proof_of (blk : GradHistoryBlock.Stmt) (rem : GradInitialRemoval.Stmt)
    (ker : HistoryInitialKernel.Stmt) (joint : HistoryJointLaw.Stmt)
    (norm : HistoryNormalisation.Stmt) (site : HistorySiteOmission.Stmt)
    (res : CompactReservedBonds.Stmt) : GradInitialGradient.Stmt :=
  gradInitialGradient_of blk rem ker joint norm site res

end SigmaModel
