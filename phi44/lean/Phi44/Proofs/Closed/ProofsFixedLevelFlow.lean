module

public import Phi44.Statements.S8b.MovingStop
import Phi44.Proofs.Closed.ProofsCumulantBoundsLargeBase
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFittedEquation
import Phi44.Proofs.Closed.ProofsFlowBareDerivative
import Phi44.Proofs.Closed.ProofsFlowGaussianAverages
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsInterpolatedStep
import Phi44.Proofs.Closed.ProofsJointCumulantDerivCoarse
import Phi44.Proofs.Closed.ProofsReferenceSymbols
import Phi44.Proofs.Closed.ProofsShooting
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.Foundations.Fnd.Cumul.TiltedMean
import Phi44.Proofs.Foundations.Fnd.Ineq.Blocks
import Phi44.Proofs.S8b.Fixed

/-!
# `Phi44.Proofs.fixedLevelFlow`

The conditional proof `Phi44.Proofs.fixedLevelFlow_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FixedLevelFlow.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.fixedLevelFlow : Phi44.FixedLevelFlow.Stmt :=
  Phi44.Proofs.fixedLevelFlow_of
    Phi44.Proofs.tunedMass
    Phi44.Proofs.shooting
    Phi44.Proofs.fittedEquation
    Phi44.Proofs.referenceSymbols
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.interpolatedStep
    Phi44.Proofs.cumulantBoundsLargeBase
    Phi44.Proofs.jointCumulantDerivCoarse
    Phi44.Proofs.tiltedMeanHasDerivWithinAtFamily
    Phi44.Proofs.jointCumulantHasDerivWithinAtFamily
    Phi44.Proofs.flowBareDerivative
    Phi44.Proofs.flowGaussianAverages
    Phi44.Proofs.blockPoincare
    Phi44.Proofs.gaussianReference

end
