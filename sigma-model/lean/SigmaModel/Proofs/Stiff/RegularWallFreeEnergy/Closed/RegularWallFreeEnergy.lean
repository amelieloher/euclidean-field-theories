module

public import SigmaModel.Proofs.Stiff.Inverse.Proof
public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Proof

/-! `RegularWallFreeEnergy.Stmt`: the inputs of `RegularWallFreeEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularWallFreeEnergy.Stmt` without open inputs. -/
theorem RegularWallFreeEnergy.proof : RegularWallFreeEnergy.Stmt :=
  RegularWallFreeEnergy.proof_of
    SigmaModel.ConditionalInverse.proof

end SigmaModel
