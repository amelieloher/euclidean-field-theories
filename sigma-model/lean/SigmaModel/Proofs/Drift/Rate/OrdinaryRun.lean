module

public import SigmaModel.Statements.Step.Users

/-!
# OrdinaryRun, L2141–L2167 and L2638–L2662

The grid strength bounds admit the starting strength to the stopped
ordinary-grid induction of the regular density theorem.
-/

public section

namespace SigmaModel

theorem OrdinaryRun.proof_of (hStep : Step.Stmt) (hGrid : GridStrength.Stmt) :
    OrdinaryRun.Stmt :=
  ordinaryRun hStep hGrid

end SigmaModel
