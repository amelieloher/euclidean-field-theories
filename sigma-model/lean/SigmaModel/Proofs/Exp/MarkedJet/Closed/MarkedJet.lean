module

public import SigmaModel.Proofs.Exp.Energy.Closed.EnergyLowerAt
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MarkedJet.Proof
public import SigmaModel.Proofs.Exp.SquareNormal.Closed.SquareError

/-! `MarkedJet.Stmt`: the inputs of `MarkedJet.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MarkedJet.Stmt` without open inputs. -/
theorem MarkedJet.proof : MarkedJet.Stmt :=
  MarkedJet.proof_of
    SigmaModel.EnergyLowerAt.proof
    SigmaModel.SquareError.proof
    SigmaModel.LargeStep.proof

end SigmaModel
