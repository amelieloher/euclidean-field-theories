module

public import SigmaModel.Proofs.Grad.Assembled.Closed.GradProjectionGradient
public import SigmaModel.Proofs.Grad.Assembled.Closed.GradStepLift
public import SigmaModel.Proofs.Grad.Assembled.GradStepProject
public import SigmaModel.Proofs.Grad.Metric.Equivalence
public import SigmaModel.Proofs.Grad.ProjectedRegularity.Proof
public import SigmaModel.Proofs.Grad.ProjectionVariance.Closed
public import SigmaModel.Proofs.Grad.ResidualPoincare.Closed.GradResidualPoincare
public import SigmaModel.Proofs.Stiff.Inverse.Proof
public import SigmaModel.Proofs.Stiff.Taylor.Proof

/-! `GradStepProject.Stmt`: the inputs of `GradStepProject.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradStepProject.Stmt` without open inputs. -/
theorem GradStepProject.proof : GradStepProject.Stmt :=
  GradStepProject.proof_of
    SigmaModel.GradStepLift.proof
    SigmaModel.ConditionalInverse.proof
    SigmaModel.ConditionalTaylor.proof
    SigmaModel.GradMetricEquivalence.proof
    SigmaModel.GradProjectedRegularity.proof
    SigmaModel.GradProjectionGradient.proof
    SigmaModel.GradResidualPoincare.proof
    SigmaModel.GradProjectionVariance.proof

end SigmaModel
