module

public import SigmaModel.Statements.Point.Assembly

/-! t.slow: Theorem E from the named statements, through the checked assembly `assembleTheoremE`. -/

public section

namespace SigmaModel

/-- Theorem E (t.slow), with inputs that are proved elsewhere. -/
theorem TheoremE.proof_of
    (hTest : PointSlowTests.Stmt) :
    TheoremE.Stmt :=
  assembleTheoremE hTest

end SigmaModel
