module

public import SigmaModel.Statements.Del.RemovalAssembly

/-!
# DelTerminalRemoval from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory
open scoped ENNReal ContDiff

/-- `DelTerminalRemoval` from its parts. -/
theorem DelTerminalRemoval.proof_of (ord : HistoryPrefixOrder.Stmt)
    (inc : DelTerminalIncrements.Stmt) (sum : DelTerminalRemovalSum.Stmt) :
    DelTerminalRemoval.Stmt :=
  delTerminalRemoval_of ord inc sum

end SigmaModel
