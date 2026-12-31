module

public import SigmaModel.Proofs.Exp.MarkedJet.Proof
public import SigmaModel.Proofs.Exp.MarkedValue.Proof

/-! # MarkedBound, l.exp.weights (L1566–L1577)

Assembly of the compulsory value and jet estimates.
-/

public section

namespace SigmaModel

theorem MarkedBound.proof_of (hE : EnergyLowerAt.Stmt) (hSq : SquareError.Stmt)
    (hS : LargeStep.Stmt) : MarkedBound.Stmt :=
  markedBound (MarkedValue.proof_of hE hSq hS) (MarkedJet.proof_of hE hSq hS)

end SigmaModel
