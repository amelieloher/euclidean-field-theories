module

public import SigmaModel.Statements.Hist.Assembly

/-!
# HistoryInverseResult from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal NNReal ContDiff

/-- `HistoryInverseResult` from its parts. -/
theorem HistoryInverseResult.proof_of (hExist : HistoryInverseExists.Stmt)
    (hEnergy : HistoryInverseEnergy.Stmt) (hScore : HistoryScoreCovariance.Stmt) :
    HistoryInverseResult.Stmt :=
  historyInverseAssembly hExist hEnergy hScore

end SigmaModel
