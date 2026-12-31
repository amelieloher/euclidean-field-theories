module

public import SigmaModel.Proofs.Euclid.Covariance.Bounds
public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidCovarianceIdentity
public import SigmaModel.Proofs.Euclid.Weighted.Inverse

/-! `EuclidWeightedCovariance.Stmt`: the inputs of `EuclidWeightedCovariance.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidWeightedCovariance.Stmt` without open inputs. -/
theorem EuclidWeightedCovariance.proof : EuclidWeightedCovariance.Stmt :=
  EuclidWeightedCovariance.proof_of
    SigmaModel.EuclidWeightedInverse.proof
    SigmaModel.EuclidCovarianceIdentity.proof

end SigmaModel
