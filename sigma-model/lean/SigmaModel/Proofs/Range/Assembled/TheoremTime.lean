module

public import SigmaModel.Statements.Range.Assembly

/-! t.time from t.gap and Theorem F of Paper 1, P2:L6615–6631. -/

public section

namespace SigmaModel

theorem TheoremTime.proof_of
    (gapThm : TheoremGap.Stmt)
    (point : TheoremF.Stmt)
    (decay : RelaxHarmonicDecay.Stmt)
    (integral : RelaxTimeIntegral.Stmt) :
    TheoremTime.Stmt :=
  assembleRelaxTime
    gapThm point decay integral

end SigmaModel
