module

public import SigmaModel.Statements.JoinCont.MeanAssembly

/-!
# JoinContTraceMean from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory Set
open scoped ContDiff

/-- `JoinContTraceMean` from its parts. -/
theorem JoinContTraceMean.proof_of (hs : JoinContStepRegular.Stmt) (hV : JoinContVariation.Stmt)
    (hT : JoinContTaylor.Stmt) (hD : JoinDefectVariation.Stmt) (hJ : JoinStepTaylor.Stmt) :
    JoinContTraceMean.Stmt :=
  JoinContMean.joinContTraceMean_of_parts hs hV hT hD hJ

end SigmaModel
