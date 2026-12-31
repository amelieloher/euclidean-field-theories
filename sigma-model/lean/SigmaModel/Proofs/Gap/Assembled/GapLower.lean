module

public import SigmaModel.Statements.Gap.Assembly

/-! The lower bound of Section 11 on all tori and on the plane, P2:L6236–6241, L6330–6331. -/

public section

namespace SigmaModel

theorem GapLower.proof_of
    (higher : GapTorusHigher.Stmt)
    (three : GapTorusThree.Stmt)
    (plane : RelaxGapPlane.Stmt)
    (close : RelaxGapClosure.Stmt) :
    GapLower.Stmt :=
  assembleGapLower
    higher three plane close

end SigmaModel
