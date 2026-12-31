module

public import SigmaModel.Proofs.Count.IntrinsicSmooth.Smooth
public import SigmaModel.Proofs.Count.IntrinsicAligned.Aligned
public import SigmaModel.Proofs.Count.IntrinsicAligned.Split
public import SigmaModel.Proofs.Count.IntrinsicKinetic.Kinetic
public import SigmaModel.Proofs.Count.IntrinsicKinetic.RootCosine
public import SigmaModel.Proofs.Count.IntrinsicPolynomial.Proof
public import SigmaModel.Proofs.Count.IntrinsicPairs.CountSmallTermPair

/-! CountIntrinsic, the intrinsic recovery of the volume and stiffness (L6944). -/

public section

namespace SigmaModel

theorem CountIntrinsic.proof : CountIntrinsic.Stmt :=
  countIntrinsic CountIntrinsicAligned.proof CountIntrinsicSplit.proof
    CountIntrinsicKinetic.proof CountIntrinsicPolynomial.proof CountIntrinsicSmooth.proof
    CountRootCosine.proof CountSmallTermPair.proof

end SigmaModel
