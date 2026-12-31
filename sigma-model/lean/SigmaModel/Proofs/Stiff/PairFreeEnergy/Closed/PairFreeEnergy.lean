module

public import SigmaModel.Proofs.Stiff.EuclidMarkedResponse.Proof
public import SigmaModel.Proofs.Stiff.ModifiedPairMoments.Closed.ModifiedPairMoments
public import SigmaModel.Proofs.Stiff.PairFamily.Proof
public import SigmaModel.Proofs.Stiff.PairFreeEnergy.Main
public import SigmaModel.Proofs.Stiff.RegularPairMoments.Closed.RegularPairMoments

/-! `PairFreeEnergy.Stmt`: the inputs of `PairFreeEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PairFreeEnergy.Stmt` without open inputs. -/
theorem PairFreeEnergy.proof : PairFreeEnergy.Stmt :=
  PairFreeEnergy.proof_of
    SigmaModel.PairFamily.proof
    SigmaModel.RegularPairMoments.proof
    SigmaModel.ModifiedPairMoments.proof
    SigmaModel.EuclidMarkedResponse.proof

end SigmaModel
