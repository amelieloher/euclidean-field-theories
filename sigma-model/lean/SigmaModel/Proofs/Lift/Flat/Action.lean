module

public import SigmaModel.Statements.Lift.Assembly
import SigmaModel.Proofs.Lift.FlatCost.Cost
import SigmaModel.Proofs.Lift.FlatCost.Poly
import SigmaModel.Proofs.Lift.FlatKinetic.Kinetic
import SigmaModel.Proofs.Lift.FlatKinetic.Remainder

/-!
# LiftFlatAction (L3892–L3900)

Assemble the kinetic, observation cost, polynomial and remainder jets of L3894.
-/

public section

namespace SigmaModel

theorem LiftFlatAction.proof : LiftFlatAction.Stmt :=
  liftFlatAction_of_parts LiftFlatKinetic.proof LiftFlatCost.proof
    LiftFlatPoly.proof LiftFlatRemainder.proof

end SigmaModel
