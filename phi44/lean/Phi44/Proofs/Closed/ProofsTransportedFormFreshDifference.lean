module

public import Phi44.Statements.S7b.TransportedFormVariation
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Closed.ProofsHelfferSjostrandCovariance
import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsTransferBounds
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransferMatrixSmoothInParameters
import Phi44.Proofs.Closed.ProofsWeightRenewal
import Phi44.Proofs.Foundations.Fnd.Cumul.TiltedMean
import Phi44.Proofs.S7b.Fresh
import Phi44.Proofs.S7b.Gibbs
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Mode

/-!
# `Phi44.Proofs.transportedFormFreshDifference`

The conditional proof `Phi44.Proofs.transportedFormFreshDifference_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransportedForm.FreshDifference.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transportedFormFreshDifference : Phi44.TransportedForm.FreshDifference.Stmt :=
  Phi44.Proofs.transportedFormFreshDifference_of
    Phi44.Proofs.transferBounds
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.modeShift
    Phi44.Proofs.gibbsLawExpMoments
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.hsInverseOfClassical
    Phi44.Proofs.helfferSjostrandCovariance
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.transferMatrixSmoothInParameters
    Phi44.Proofs.tiltedMeanHasDerivWithinAtFamily
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.weightRenewal

end
