module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
public import SigmaModel.Proofs.FormCalc.Mass.Proof
public import SigmaModel.Proofs.Mass.LocalCost.Closed.MassLocalCost
public import SigmaModel.Proofs.Mass.LocalDirection.Closed.MassLocalDirection
public import SigmaModel.Proofs.Mass.Pairing.Assembly
public import SigmaModel.Proofs.Mass.Trial.Proof

/-! `MassAngles.Stmt`: the inputs of `MassAngles.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassAngles.Stmt` without open inputs. -/
theorem MassAngles.proof : MassAngles.Stmt :=
  MassAngles.proof_of
    SigmaModel.MassLocalDirection.proof
    SigmaModel.MassLocalCost.proof
    SigmaModel.MassAngleTrial.proof
    SigmaModel.FormCalc.MassPairing.proof
    SigmaModel.Bg.FormComplexify.proof

end SigmaModel
