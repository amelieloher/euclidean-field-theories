module

public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidHeatGradient
public import SigmaModel.Proofs.Euclid.Covariance.Identity
public import SigmaModel.Proofs.Euclid.Heat.Equation
public import SigmaModel.Proofs.Euclid.Heat.Invariant
public import SigmaModel.Proofs.Euclid.Noise.Exists
public import SigmaModel.Proofs.Euclid.VectorHeat.Response

/-! `EuclidCovarianceIdentity.Stmt`: the inputs of `EuclidCovarianceIdentity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidCovarianceIdentity.Stmt` without open inputs. -/
theorem EuclidCovarianceIdentity.proof : EuclidCovarianceIdentity.Stmt :=
  EuclidCovarianceIdentity.proof_of
    SigmaModel.EuclidNoiseExists.proof
    SigmaModel.EuclidHeatEquation.proof
    SigmaModel.EuclidFlowInvariant.proof
    SigmaModel.EuclidHeatGradient.proof
    SigmaModel.EuclidResponseRepresentation.proof

end SigmaModel
