module

public import SigmaModel.Statements.Tilt.FailAssembly

/-!
# TiltFailRuns from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Tilt.FailAsm

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Tilt SigmaModel.Compact
open SigmaModel.Stiff
open scoped ENNReal

/-- `TiltFailRuns` from its parts. -/
theorem _root_.SigmaModel.TiltFailRuns.proof_of (h1 : TiltOneFail.Stmt) (h2 : TiltMultiFail.Stmt)
    (h3 : TiltFail.Stmt)
    (hn : HistoryNormalisation.Stmt) (hb : HistoryInsertionBalance.Stmt)
    (hr : HistoryBirthRates.Stmt) (hw : HistoryWordSum.Stmt) (hT : CalTiltProjection.Stmt)
    (hI : TiltReferenceIncoming.Stmt) : TiltFailRuns.Stmt :=
  _root_.SigmaModel.tiltFailRuns_of_parts h1 h2 h3 hn hb hr hw hT hI

end SigmaModel.Tilt.FailAsm
