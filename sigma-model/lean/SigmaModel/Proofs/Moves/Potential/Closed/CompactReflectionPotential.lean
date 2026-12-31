module

public import SigmaModel.Proofs.Moves.Potential.Reflection
public import SigmaModel.Proofs.Moves.ReflectedBoundary.Boundary
public import SigmaModel.Proofs.Moves.ReflectedIsolate.Proof
public import SigmaModel.Proofs.Moves.ReflectedMagnitude.Magnitude

/-! `CompactReflectionPotential.Stmt`: the inputs of `CompactReflectionPotential.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReflectionPotential.Stmt` without open inputs. -/
theorem CompactReflectionPotential.proof : CompactReflectionPotential.Stmt :=
  CompactReflectionPotential.proof_of
    SigmaModel.CompactReflectedIsolate.proof
    SigmaModel.CompactReflectedMagnitude.proof
    SigmaModel.CompactReflectedBoundary.proof

end SigmaModel
