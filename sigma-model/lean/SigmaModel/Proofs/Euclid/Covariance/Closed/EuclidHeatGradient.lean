module

public import SigmaModel.Proofs.Euclid.Covariance.HeatGradient
public import SigmaModel.Proofs.Euclid.Flow.Jacobian
public import SigmaModel.Proofs.Euclid.Flow.Regularity

/-! `EuclidHeatGradient.Stmt`: the inputs of `EuclidHeatGradient.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidHeatGradient.Stmt` without open inputs. -/
theorem EuclidHeatGradient.proof : EuclidHeatGradient.Stmt :=
  EuclidHeatGradient.proof_of
    SigmaModel.EuclidFlowRegularity.proof
    SigmaModel.EuclidFlowJacobian.proof

end SigmaModel
