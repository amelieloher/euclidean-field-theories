module

public import SigmaModel.Statements.Grad.Assembly

/-!
# GradProjectionGradient from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory Filter
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff SigmaModel.Hist
open scoped Topology

/-- `GradProjectionGradient` from its parts. -/
theorem GradProjectionGradient.proof_of
    (direct : GradProjectionDirect.Stmt) (omits : GradProjectionOmissions.Stmt) :
    GradProjectionGradient.Stmt :=
  gradProjectionGradient_of direct omits

end SigmaModel
