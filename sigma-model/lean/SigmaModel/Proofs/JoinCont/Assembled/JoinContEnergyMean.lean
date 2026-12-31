module

public import SigmaModel.Statements.JoinCont.MeanAssembly

/-!
# JoinContEnergyMean from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory Set
open scoped ContDiff

/-- `JoinContEnergyMean` from its parts. -/
theorem JoinContEnergyMean.proof_of (hs : JoinContStepRegular.Stmt) (hV : JoinContVariation.Stmt)
    (hT : JoinContTaylor.Stmt) : JoinContEnergyMean.Stmt :=
  JoinContMean.joinContEnergyMean_of_parts hs hV hT

end SigmaModel
