module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.S12.Chain

/-!
# `Phi44.Proofs.chainConsistency`

The conditional proof `Phi44.Proofs.chainConsistency_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ChainConsistency.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.chainConsistency : Phi44.ChainConsistency.Stmt :=
  Phi44.Proofs.chainConsistency_of
    Phi44.Proofs.flowDomain
    Phi44.Proofs.observationPosterior

end
