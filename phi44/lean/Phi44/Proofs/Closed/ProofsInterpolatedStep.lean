module

public import Phi44.Statements.S8a.Interp
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsJointCumulantDerivParameter
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Phi44.Proofs.Foundations.Fnd.Cumul.Laplace
import Phi44.Proofs.S8a.Interp

/-!
# `Phi44.Proofs.interpolatedStep`

The conditional proof `Phi44.Proofs.interpolatedStep_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.InterpolatedStep.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.interpolatedStep : Phi44.InterpolatedStep.Stmt :=
  Phi44.Proofs.interpolatedStep_of
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.referenceChain
    Phi44.Proofs.gibbsLawQuadratic
    Phi44.Proofs.jointCumulantDerivParameter
    Phi44.Proofs.logLaplaceCumulant

end
