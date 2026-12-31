module

public import Phi44.Statements.S8b.Exports
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsBrascampLieb
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsInfraredBound
import Phi44.Proofs.Closed.ProofsInterpolatedStep
import Phi44.Proofs.Closed.ProofsJContractionPartI
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsLevelMoments
import Phi44.Proofs.Closed.ProofsOddObservable
import Phi44.Proofs.Closed.ProofsOddObservableStep
import Phi44.Proofs.Closed.ProofsPerturbationCumulants
import Phi44.Proofs.Closed.ProofsReferenceSymbols
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsWavePredictionIntegrable
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S8b.Exports

/-!
# `Phi44.Proofs.flowExports`

The conditional proof `Phi44.Proofs.flowExports_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FlowExports.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.flowExports : Phi44.FlowExports.Stmt :=
  Phi44.Proofs.flowExports_of
    Phi44.Proofs.levelMoments
    Phi44.Proofs.oddObservable
    Phi44.Proofs.oddObservableStep
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.tunedMass
    Phi44.Proofs.referenceSymbols
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.infraredBound
    Phi44.Proofs.brascampLieb
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.observationPosterior
    Phi44.Proofs.firstObservationPosteriorSite
    Phi44.Proofs.flowDomain
    Phi44.Proofs.wavePredictionIntegrable
    Phi44.Proofs.interpolatedStep
    Phi44.Proofs.perturbationCumulants
    Phi44.Proofs.jContractionPartI

end
