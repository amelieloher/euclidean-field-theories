module

public import SigmaModel.Proofs.Euclid.Covariance.Bounds
public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidCovarianceIdentity

/-! `EuclidPoincare.Stmt`: the inputs of `EuclidPoincare.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidPoincare.Stmt` without open inputs. -/
theorem EuclidPoincare.proof : EuclidPoincare.Stmt :=
  EuclidPoincare.proof_of
    SigmaModel.EuclidCovarianceIdentity.proof

end SigmaModel
