module

public import SigmaModel.Proofs.Stiff.ModifiedPairMoments.Proof
public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Proof
public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Proof

/-! `ModifiedPairMoments.Stmt`: the inputs of `ModifiedPairMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ModifiedPairMoments.Stmt` without open inputs. -/
theorem ModifiedPairMoments.proof : ModifiedPairMoments.Stmt :=
  ModifiedPairMoments.proof_of
    SigmaModel.RegularPotentialDifference.proof
    SigmaModel.PenaltyPairMoments.proof

end SigmaModel
