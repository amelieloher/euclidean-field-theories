module

public import SigmaModel.Proofs.Exp.Translation.Proof

/-! WeightSymmetry, the assembly of the plane symmetries at L1093 and L1752. -/

public section

namespace SigmaModel

theorem WeightSymmetry.proof_of (hS : WeightSquareSymmetry.Stmt) :
    WeightSymmetry.Stmt := weightSymmetry WeightTranslation.proof hS

end SigmaModel
