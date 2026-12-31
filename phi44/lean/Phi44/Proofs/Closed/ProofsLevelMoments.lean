module

public import Phi44.Statements.S8b.OddObservables
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsBrascampLieb
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.Fnd.Cumul.SubGaussian
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S8b.Subgauss

/-!
# `Phi44.Proofs.levelMoments`

The conditional proof `Phi44.Proofs.levelMoments_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.LevelMoments.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.levelMoments : Phi44.LevelMoments.Stmt :=
  Phi44.Proofs.levelMoments_of
    Phi44.Proofs.tunedMass
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.brascampLieb
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.subGaussianOfTiltedVariance
    Phi44.Proofs.firstObservationPosteriorSite
    Phi44.Proofs.flowDomain
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.observationPosterior

end
