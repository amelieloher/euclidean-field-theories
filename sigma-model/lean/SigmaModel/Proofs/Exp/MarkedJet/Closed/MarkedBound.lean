module

public import SigmaModel.Proofs.Exp.Energy.Closed.EnergyLowerAt
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MarkedJet.Bound
public import SigmaModel.Proofs.Exp.SquareNormal.Closed.SquareError

/-! `MarkedBound.Stmt`: the inputs of `MarkedBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MarkedBound.Stmt` without open inputs. -/
theorem MarkedBound.proof : MarkedBound.Stmt :=
  MarkedBound.proof_of
    SigmaModel.EnergyLowerAt.proof
    SigmaModel.SquareError.proof
    SigmaModel.LargeStep.proof

end SigmaModel
