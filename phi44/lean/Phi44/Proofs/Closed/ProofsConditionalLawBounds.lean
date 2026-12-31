module

public import Phi44.Statements.S7b.ConditionalLawBounds
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsBrascampLieb
import Phi44.Proofs.Closed.ProofsHelfferSjostrandCovariance
import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.Closed.ProofsJointCumulantDerivCoarse
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Foundations.Fnd.Cumul.SubGaussian
import Phi44.Proofs.Foundations.Fnd.SobHardy.Torus
import Phi44.Proofs.S7b.Cond
import Phi44.Proofs.S7b.Gibbs.Moments

/-!
# `Phi44.Proofs.conditionalLawBounds`

The conditional proof `Phi44.Proofs.conditionalLawBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ConditionalLawBounds.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.conditionalLawBounds : Phi44.ConditionalLawBounds.Stmt :=
  Phi44.Proofs.conditionalLawBounds_of
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.torusSobolevHardy
    Phi44.Proofs.gibbsLawExpMoments
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.helfferSjostrandCovariance
    Phi44.Proofs.brascampLieb
    Phi44.Proofs.subGaussianOfTiltedVariance
    Phi44.Proofs.jointCumulantDerivCoarse
    Phi44.Proofs.boundsAtEveryField

end
