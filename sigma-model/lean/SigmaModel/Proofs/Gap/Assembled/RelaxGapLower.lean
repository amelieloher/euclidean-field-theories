module

public import SigmaModel.Statements.Gap.Assembly

/-! The input of Section 12 from the lower bound of Section 11. -/

public section

namespace SigmaModel

theorem RelaxGapLower.proof_of
    (h : GapLower.Stmt) :
    RelaxGapLower.Stmt :=
  gapLowerToRange
    h

end SigmaModel
