module

public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S1011.Level

/-!
# `Phi44.Proofs.levelLawChain`

The conditional proof `Phi44.Proofs.levelLawChain_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.LevelLawChain.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.levelLawChain : Phi44.LevelLawChain.Stmt :=
  Phi44.Proofs.levelLawChain_of
    Phi44.Proofs.flowDomain
    Phi44.Proofs.observationPosterior
    Phi44.Proofs.firstObservationPosterior
    Phi44.Proofs.firstObservationPosteriorSite

end
