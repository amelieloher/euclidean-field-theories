module

public import SigmaModel.Proofs.Mass.Cylinder.Closed.MassCylinderMoments
public import SigmaModel.Proofs.Mass.Cylinder.Gap

/-! `MassCylinder.Stmt`: the inputs of `MassCylinder.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassCylinder.Stmt` without open inputs. -/
theorem MassCylinder.proof : MassCylinder.Stmt :=
  MassCylinder.proof_of
    SigmaModel.MassCylinderMoments.proof

end SigmaModel
