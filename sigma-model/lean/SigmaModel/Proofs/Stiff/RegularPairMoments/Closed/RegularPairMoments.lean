module

public import SigmaModel.Proofs.Stiff.RegularPairMoments.Proof
public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Proof
public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Final

/-! `RegularPairMoments.Stmt`: the inputs of `RegularPairMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularPairMoments.Stmt` without open inputs. -/
theorem RegularPairMoments.proof : RegularPairMoments.Stmt :=
  RegularPairMoments.proof_of
    SigmaModel.RegularPotentialJets.proof
    SigmaModel.RegularPotentialDifference.proof

end SigmaModel
