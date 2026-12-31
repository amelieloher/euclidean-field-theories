module

public import SigmaModel.Statements.Gap.Assembly

/-! t.gap from the lower bound of Section 11 and Theorem E of Paper 1, P2:L285–292. -/

public section

namespace SigmaModel

theorem TheoremGap.proof_of
    (h : GapLower.Stmt)
    (upper : TheoremE.Stmt) :
    TheoremGap.Stmt :=
  assembleGap
    h upper

end SigmaModel
