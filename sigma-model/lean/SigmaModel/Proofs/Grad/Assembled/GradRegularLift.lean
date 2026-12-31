module

public import SigmaModel.Statements.Grad.ResponseParts

/-!
# GradRegularLift from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped ContDiff NNReal ENNReal

/-- `GradRegularLift` from its parts. -/
theorem GradRegularLift.proof_of (ex : GradResponseExists.Stmt) (norm : GradResponseNorm.Stmt)
    (mean : GradResponseMean.Stmt) (vel : GradResponseVelocity.Stmt)
    (form : GradResponseFormula.Stmt) : GradRegularLift.Stmt :=
  gradRegularLift_of ex norm mean vel form

end SigmaModel
