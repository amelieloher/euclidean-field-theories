module

public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S8b.FlowDomain

/-!
# `Phi44.Proofs.flowDomain`

The conditional proof `Phi44.Proofs.flowDomain_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FlowDomain.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.flowDomain : Phi44.FlowDomain.Stmt :=
  Phi44.Proofs.flowDomain_of
    Phi44.Proofs.firstObservationPosteriorSite
    Phi44.Proofs.firstObservationPosterior
    Phi44.Proofs.observationPosterior

end
