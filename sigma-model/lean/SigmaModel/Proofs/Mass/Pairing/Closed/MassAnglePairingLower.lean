module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
public import SigmaModel.Proofs.Mass.Pairing.Lower

/-! `MassAnglePairingLower.Stmt`: the inputs of `MassAnglePairingLower.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassAnglePairingLower.Stmt` without open inputs. -/
theorem MassAnglePairingLower.proof : MassAnglePairingLower.Stmt :=
  MassAnglePairingLower.proof_of
    SigmaModel.Bg.FormComplexify.proof

end SigmaModel
