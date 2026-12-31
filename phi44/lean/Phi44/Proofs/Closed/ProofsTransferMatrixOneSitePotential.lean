module

public import Phi44.Defs.S7b.HelfferSjostrand

import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.S7b.Gibbs
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Transfer

/-!
# `Phi44.Proofs.transferMatrixOneSitePotential`

The conditional proof `Phi44.Proofs.transferMatrixOneSitePotential_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransferMatrix.OneSitePotential.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transferMatrixOneSitePotential : Phi44.TransferMatrix.OneSitePotential.Stmt :=
  Phi44.Proofs.transferMatrixOneSitePotential_of
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.hsInverseOfClassical
    Phi44.Proofs.gibbsLawExpMoments

end
