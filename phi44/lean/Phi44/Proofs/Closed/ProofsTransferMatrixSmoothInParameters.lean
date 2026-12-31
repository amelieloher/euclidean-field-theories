module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.SmoothContCont

/-!
# `Phi44.Proofs.transferMatrixSmoothInParameters`

The conditional proof `Phi44.Proofs.transferMatrixSmoothInParameters_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransferMatrix.SmoothInParameters.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transferMatrixSmoothInParameters : Phi44.TransferMatrix.SmoothInParameters.Stmt :=
  Phi44.Proofs.transferMatrixSmoothInParameters_of
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.gibbsLawExpMoments

end
