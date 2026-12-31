module

public import SigmaModel.Statements.Hist.Assembly

/-!
# HistoryPrefixResult from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal NNReal ContDiff

/-- `HistoryPrefixResult` from its parts. -/
theorem HistoryPrefixResult.proof_of (hOrder : HistoryPrefixOrder.Stmt)
    (hEnds : HistoryPrefixEndpoints.Stmt) (hPath : HistoryPrefixPaths.Stmt) :
    HistoryPrefixResult.Stmt :=
  historyPrefixAssembly hOrder hEnds hPath

end SigmaModel
