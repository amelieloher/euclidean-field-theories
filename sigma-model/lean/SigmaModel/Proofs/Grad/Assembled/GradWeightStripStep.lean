module

public import SigmaModel.Statements.Grad.WeightParts

/-!
# GradWeightStripStep from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

/-- `GradWeightStripStep` from its parts. -/
theorem GradWeightStripStep.proof_of (col : GradStripColumns.Stmt) (mass : GradStripMass.Stmt)
    (sig : GradStripSigma.Stmt) (fold : GradStripFold.Stmt) : GradWeightStripStep.Stmt :=
  gradWeightStripStep_of col mass sig fold

end SigmaModel
