module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Proof
public import SigmaModel.Proofs.Exp.SquareSymmetry.Assembly

/-! WeightSymmetry, the assembly of the plane symmetries at L1093 and L1752. -/

public section

namespace SigmaModel

theorem WeightSymmetry.proof : WeightSymmetry.Stmt :=
  WeightSymmetry.proof_of WeightSquareSymmetry.proof

end SigmaModel
