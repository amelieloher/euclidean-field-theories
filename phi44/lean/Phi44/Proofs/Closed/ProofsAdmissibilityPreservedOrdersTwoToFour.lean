module

public import Phi44.Statements.S7b.AdmissibilityPreserved
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsCoercivityWithMultiplier
import Phi44.Proofs.Closed.ProofsColumnContraction
import Phi44.Proofs.Closed.ProofsJointCumulantDerivCoarse
import Phi44.Proofs.Closed.ProofsJointCumulantDerivParameter
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsStepImageDerivatives
import Phi44.Proofs.Closed.ProofsWeightRenewal
import Phi44.Proofs.Closed.ProofsWeightedCumulantBounds
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Gaussian
import Phi44.Proofs.Foundations.Fnd.Cumul.LeonovShiryaev
import Phi44.Proofs.Foundations.S7.Bg.Capacity
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Mode
import Phi44.Proofs.S7b.Ord24

/-!
# `Phi44.Proofs.admissibilityPreservedOrdersTwoToFour`

The conditional proof `Phi44.Proofs.admissibilityPreservedOrdersTwoToFour_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.AdmissibilityPreserved.OrdersTwoToFour.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.admissibilityPreservedOrdersTwoToFour : Phi44.AdmissibilityPreserved.OrdersTwoToFour.Stmt :=
  Phi44.Proofs.admissibilityPreservedOrdersTwoToFour_of
    Phi44.Proofs.modeShift
    Phi44.Proofs.stepImageDerivatives
    Phi44.Proofs.jointCumulantDerivParameter
    Phi44.Proofs.jointCumulantDerivCoarse
    Phi44.Proofs.jointCumulantMultilinear
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.gibbsLawExpMoments
    Phi44.Proofs.gibbsLawQuadratic
    Phi44.Proofs.gaussianCumulants
    Phi44.Proofs.leonovShiryaev
    Phi44.Proofs.coercivityWithMultiplier
    Phi44.Proofs.weightRenewal
    Phi44.Proofs.capacityNormalization
    Phi44.Proofs.columnContraction
    Phi44.Proofs.weightedCumulantBounds
    Phi44.Proofs.boundsAtEveryField

end
