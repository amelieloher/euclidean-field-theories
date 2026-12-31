module

public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsStepImageDerivatives
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.Foundations.Fnd.Cumul.TiltedMean
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S8b.FlowDiff.Bare

/-!
# `Phi44.Proofs.flowBareDerivative`

The conditional proof `Phi44.Proofs.flowBareDerivative_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FlowBareDerivative.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.flowBareDerivative : Phi44.FlowBareDerivative.Stmt :=
  Phi44.Proofs.flowBareDerivative_of
    Phi44.Proofs.flowDomain
    Phi44.Proofs.firstObservationPosteriorSite
    Phi44.Proofs.observationPosterior
    Phi44.Proofs.stepImageDerivatives
    Phi44.Proofs.tiltedMeanHasDerivWithinAtFamily
    Phi44.Proofs.jointCumulantHasDerivWithinAtFamily

end
