module

public import SigmaModel.Statements.Del.RemovalAssembly

/-!
# DelRegularRemoval from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory
open scoped ENNReal ContDiff

/-- `DelRegularRemoval` from its parts. -/
theorem DelRegularRemoval.proof_of (ord : HistoryPrefixOrder.Stmt)
    (inc : DelStepIncrements.Stmt) (sum : DelStepRemovalSum.Stmt) :
    DelRegularRemoval.Stmt :=
  delRegularRemoval_of ord inc sum

end SigmaModel
