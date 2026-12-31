module

public import SigmaModel.Proofs.Lift.InverseSource.Proof
public import SigmaModel.Proofs.Lift.Velocity.Proof

/-! `LiftVelocityExpansion.Stmt`: the inputs of `LiftVelocityExpansion.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftVelocityExpansion.Stmt` without open inputs. -/
theorem LiftVelocityExpansion.proof : LiftVelocityExpansion.Stmt :=
  LiftVelocityExpansion.proof_of
    SigmaModel.LiftInverseSourceExpansion.proof

end SigmaModel
