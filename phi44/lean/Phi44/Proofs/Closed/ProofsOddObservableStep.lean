module

public import Phi44.Statements.S8b.OddObservables
import Phi44.Proofs.Closed.ProofsCumulantBoundsAbsoluteBase
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsInterpolatedStep
import Phi44.Proofs.Closed.ProofsJContractionAnyRate
import Phi44.Proofs.Closed.ProofsJContractionPartI
import Phi44.Proofs.Closed.ProofsJointCumulantDerivCoarse
import Phi44.Proofs.Closed.ProofsPerturbationCumulants
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.S8b.OddStep

/-!
# `Phi44.Proofs.oddObservableStep`

The conditional proof `Phi44.Proofs.oddObservableStep_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.OddObservableStep.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.oddObservableStep : Phi44.OddObservableStep.Stmt :=
  Phi44.Proofs.oddObservableStep_of
    Phi44.Proofs.interpolatedStep
    Phi44.Proofs.perturbationCumulants
    Phi44.Proofs.cumulantBoundsAbsoluteBase
    Phi44.Proofs.jointCumulantDerivCoarse
    Phi44.Proofs.jContractionPartI
    Phi44.Proofs.jContractionAnyRate
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowDomain
    Phi44.Proofs.observationPosterior

end
