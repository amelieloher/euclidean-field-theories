module

public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S8b.FlowDomain

/-!
# `Phi44.Proofs.wavePredictionIntegrable`

The conditional proof `Phi44.Proofs.wavePredictionIntegrable_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.WavePredictionIntegrable.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.wavePredictionIntegrable : Phi44.WavePredictionIntegrable.Stmt :=
  Phi44.Proofs.wavePredictionIntegrable_of
    Phi44.Proofs.flowDomain
    Phi44.Proofs.firstObservationPosteriorSite
    Phi44.Proofs.firstObservationPosterior
    Phi44.Proofs.observationPosterior

end
