module

public import SigmaModel.Proofs.Gap.ChainProjection
public import SigmaModel.Proofs.Grad.Assembled.Closed.GradInitialGradient
public import SigmaModel.Proofs.Grad.Assembled.Closed.GradStepProject
public import SigmaModel.Proofs.Grad.Closed.GradChainWeights
public import SigmaModel.Proofs.Grad.Metric.Equivalence
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional

/-! `GapChainProjection.Stmt`: the inputs of `GapChainProjection.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapChainProjection.Stmt` without open inputs. -/
theorem GapChainProjection.proof : GapChainProjection.Stmt :=
  GapChainProjection.proof_of
    SigmaModel.GradChainWeights.proof
    SigmaModel.ChainConditional.proof
    SigmaModel.GradMetricEquivalence.proof
    SigmaModel.GradStepProject.proof
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryObservationKernel.proof
    SigmaModel.GradInitialGradient.proof

end SigmaModel
