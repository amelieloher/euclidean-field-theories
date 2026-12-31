module

public import Phi44.Statements.S7.WeightRenewal
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsCoercivityWithMultiplier
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceInequalities
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Ineq.Boxes
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Phi44.Proofs.Foundations.Fnd.SobHardy.Torus
import Phi44.Proofs.Foundations.S7.Bg.Capacity
import Phi44.Proofs.S7.Capacity
import Phi44.Proofs.S7.Deltaw

/-!
# `Phi44.Proofs.weightRenewal`

The conditional proof `Phi44.Proofs.weightRenewal_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.WeightRenewal.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.weightRenewal : Phi44.WeightRenewal.Stmt :=
  Phi44.Proofs.weightRenewal_of
    Phi44.Proofs.coercivityWithMultiplier
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.boundsAtEveryFieldDeltaw
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferencePlaneWave
    Phi44.Proofs.gaussianReferenceInequalities
    Phi44.Proofs.capacityNormalization
    Phi44.Proofs.torusSobolevHardy
    Phi44.Proofs.completingSquare
    Phi44.Proofs.neumannPoincareBox
    Phi44.Proofs.blockAverageAdjointPlaneWave

end
