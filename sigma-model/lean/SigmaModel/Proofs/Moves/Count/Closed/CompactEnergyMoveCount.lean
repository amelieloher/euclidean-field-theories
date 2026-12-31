module

public import SigmaModel.Proofs.Moves.Count.EnergyCount
public import SigmaModel.Proofs.Moves.Potential.Closed.CompactReflectionPotential

/-! `CompactEnergyMoveCount.Stmt`: the inputs of `CompactEnergyMoveCount.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactEnergyMoveCount.Stmt` without open inputs. -/
theorem CompactEnergyMoveCount.proof : CompactEnergyMoveCount.Stmt :=
  CompactEnergyMoveCount.proof_of
    SigmaModel.CompactReflectionPotential.proof

end SigmaModel
