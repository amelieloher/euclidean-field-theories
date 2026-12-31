module

public import SigmaModel.Proofs.Stiff.RegularFamily.Main
public import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Proof
public import SigmaModel.Proofs.Stiff.RegularOutput.Proof
public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Closed.RegularWallFreeEnergy
public import SigmaModel.Proofs.Stiff.WallLimit.Main

/-! `RegularFreeEnergy.Stmt`: the inputs of `RegularFreeEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularFreeEnergy.Stmt` without open inputs. -/
theorem RegularFreeEnergy.proof : RegularFreeEnergy.Stmt :=
  RegularFreeEnergy.proof_of
    SigmaModel.RegularWallFreeEnergy.proof
    SigmaModel.ConditionalWallLimit.proof
    SigmaModel.RegularOutput.proof
    SigmaModel.RegularFamily.proof

end SigmaModel
