module

public import Phi44.Statements.S1011.TwoChains
import Phi44.Proofs.Closed.ProofsConditionalExpectationGradient
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Closed.ProofsCumulantBoundsLargeBase
import Phi44.Proofs.Closed.ProofsHelfferSjostrandCovariance
import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.Closed.ProofsJointCumulantDerivCoarse
import Phi44.Proofs.Closed.ProofsJointCumulantDerivParameter
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsTransferBounds
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.LeonovShiryaev
import Phi44.Proofs.S1011.Chains

/-!
# `Phi44.Proofs.twoChains`

The conditional proof `Phi44.Proofs.twoChains_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TwoChains.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.twoChains : Phi44.TwoChains.Stmt :=
  Phi44.Proofs.twoChains_of
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.transferBounds
    Phi44.Proofs.cumulantBoundsLargeBase
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.helfferSjostrandCovariance
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.conditionalExpectationGradient
    Phi44.Proofs.jointCumulantDerivCoarse
    Phi44.Proofs.jointCumulantDerivParameter
    Phi44.Proofs.jointCumulantMultilinear
    Phi44.Proofs.leonovShiryaev
    Phi44.Proofs.observationPosterior

end
