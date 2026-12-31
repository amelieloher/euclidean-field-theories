module

public import SigmaModel.Statements.JoinCont.WalkAssembly

/-!
# JoinContPotentialWalk from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory Set
open scoped ContDiff
open JoinContMean

/-- `JoinContPotentialWalk` from its parts. -/
theorem JoinContPotentialWalk.proof_of (hg : JoinGreedyWalk.Stmt) (hs : JoinContStepRegular.Stmt)
    (hE : JoinContEnergyMean.Stmt) (hP : JoinContPotentialTaylor.Stmt) :
    JoinContPotentialWalk.Stmt :=
  joinContPotentialWalk_of_parts hg hs hE hP

end SigmaModel
