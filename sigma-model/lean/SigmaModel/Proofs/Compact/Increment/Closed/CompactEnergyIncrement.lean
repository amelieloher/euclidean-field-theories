module

public import SigmaModel.Proofs.Compact.Increment.Increment
public import SigmaModel.Proofs.Moves.ReflectedIsolate.Proof
public import SigmaModel.Proofs.Moves.ReflectedMagnitude.Magnitude
public import SigmaModel.Proofs.Moves.ReflectedQuartic.Proof
public import SigmaModel.Proofs.Moves.RemainderAgreement.Proof

/-! `CompactEnergyIncrement.Stmt`: the inputs of `CompactEnergyIncrement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactEnergyIncrement.Stmt` without open inputs. -/
theorem CompactEnergyIncrement.proof : CompactEnergyIncrement.Stmt :=
  CompactEnergyIncrement.proof_of
    SigmaModel.CompactRemainderAgreement.proof
    SigmaModel.CompactReflectedIsolate.proof
    SigmaModel.CompactReflectedMagnitude.proof
    SigmaModel.CompactReflectedQuartic.proof

end SigmaModel
