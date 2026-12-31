module

public import SigmaModel.Proofs.Mass.Pairing.Closed.MassAngles
public import SigmaModel.Proofs.Mass.Witness.Plane
public import SigmaModel.Proofs.Reflection.Edge.Masses
public import SigmaModel.Proofs.Screen.Decay.Closed.ScreenDecay

/-! `MassPlane.Stmt`: the inputs of `MassPlane.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassPlane.Stmt` without open inputs. -/
theorem MassPlane.proof : MassPlane.Stmt :=
  MassPlane.proof_of
    SigmaModel.PlaneMasses.proof
    SigmaModel.ScreenDecay.proof
    SigmaModel.MassAngles.proof

end SigmaModel
