module

public import SigmaModel.Statements.JoinCont.DriftAssembly

/-!
# JoinContPotentialTaylor from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory Set
open scoped ContDiff
open JoinContMean

/-- `JoinContPotentialTaylor` from its parts. -/
theorem JoinContPotentialTaylor.proof_of (hs : JoinContStepRegular.Stmt)
    (hE : JoinContEnergyMean.Stmt) (hT : JoinContTraceMean.Stmt) (hW : JoinContWeightMean.Stmt) :
    JoinContPotentialTaylor.Stmt :=
  joinContPotentialTaylor_of_parts hs hE hT hW

end SigmaModel
