module

public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Closed.ProofsFlowBareDerivative
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsStepImageDerivatives
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.Foundations.Fnd.Cumul.TiltedMean
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Phi44.Proofs.S8b.FlowDiff

/-!
# `Phi44.Proofs.flowGaussianAverages`

The conditional proof `Phi44.Proofs.flowGaussianAverages_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FlowGaussianAverages.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.flowGaussianAverages : Phi44.FlowGaussianAverages.Stmt :=
  Phi44.Proofs.flowGaussianAverages_of
    Phi44.Proofs.flowDomain
    Phi44.Proofs.flowBareDerivative
    Phi44.Proofs.firstObservationPosteriorSite
    Phi44.Proofs.observationPosterior
    Phi44.Proofs.stepImageDerivatives
    Phi44.Proofs.tiltedMeanHasDerivWithinAtFamily
    Phi44.Proofs.jointCumulantHasDerivWithinAtFamily
    Phi44.Proofs.referenceMatricesPosDef
    Phi44.Proofs.referenceMatricesContDiff

end
