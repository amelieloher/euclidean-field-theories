module

public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidCovarianceIdentity
public import SigmaModel.Proofs.Euclid.Parameters.VelocityIdentity

/-! `EuclidVelocityIdentity.Stmt`: the inputs of `EuclidVelocityIdentity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidVelocityIdentity.Stmt` without open inputs. -/
theorem EuclidVelocityIdentity.proof : EuclidVelocityIdentity.Stmt :=
  EuclidVelocityIdentity.proof_of
    SigmaModel.EuclidCovarianceIdentity.proof

end SigmaModel
