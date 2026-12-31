module

public import Phi44.Defs.S7b.TransportedForm
import Phi44.Proofs.Closed.ProofsTransferMatrixSmoothInParameters
import Phi44.Proofs.Foundations.Fnd.Cumul.TiltedMean
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.SmoothCont

/-!
# `Phi44.Proofs.transportedFormRegular`

The conditional proof `Phi44.Proofs.transportedFormRegular_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransportedForm.Regular.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transportedFormRegular : Phi44.TransportedForm.Regular.Stmt :=
  Phi44.Proofs.transportedFormRegular_of
    Phi44.Proofs.transferMatrixSmoothInParameters
    Phi44.Proofs.tiltedMeanHasDerivWithinAtFamily
    Phi44.Proofs.gibbsLawExpMoments

end
