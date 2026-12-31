module

public import SigmaModel.Proofs.Exp.Energy.Closed.EnergyLowerAt
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MarkedValue.Proof
public import SigmaModel.Proofs.Exp.SquareNormal.Closed.SquareError

/-! `MarkedValue.Stmt`: the inputs of `MarkedValue.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MarkedValue.Stmt` without open inputs. -/
theorem MarkedValue.proof : MarkedValue.Stmt :=
  MarkedValue.proof_of
    SigmaModel.EnergyLowerAt.proof
    SigmaModel.SquareError.proof
    SigmaModel.LargeStep.proof

end SigmaModel
