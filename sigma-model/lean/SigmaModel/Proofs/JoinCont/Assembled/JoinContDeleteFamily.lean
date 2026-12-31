module

public import SigmaModel.Statements.JoinCont.Assembly

/-!
# JoinContDeleteFamily from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel



/-- `JoinContDeleteFamily` from its parts. -/
theorem JoinContDeleteFamily.proof_of (hOne : JoinContDeleteOne.Stmt) :
    JoinContDeleteFamily.Stmt :=
  joinContDeleteFamily_of_deleteOne hOne

end SigmaModel
