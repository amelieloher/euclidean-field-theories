module

public import SigmaModel.Proofs.Exp.Energy.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep

/-! `EnergyLowerAt.Stmt`: the inputs of `EnergyLowerAt.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EnergyLowerAt.Stmt` without open inputs. -/
theorem EnergyLowerAt.proof : EnergyLowerAt.Stmt :=
  EnergyLowerAt.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
