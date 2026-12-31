module

public import SigmaModel.Statements.Grad.LiftParts

/-!
# GradLocalTaylor from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped ContDiff NNReal ENNReal

/-- `GradLocalTaylor` from its parts. -/
theorem GradLocalTaylor.proof_of (zero : GradTaylorJetsZero.Stmt) (mini : GradTaylorMinimum.Stmt)
    (law : GradTaylorJetsLaw.Stmt) : GradLocalTaylor.Stmt :=
  gradLocalTaylor_of zero mini law

end SigmaModel
