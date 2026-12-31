module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.S7b.Gibbs
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Transfer.Existence

/-!
# `Phi44.Proofs.transferMatrixExistsUnique`

The conditional proof `Phi44.Proofs.transferMatrixExistsUnique_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransferMatrix.ExistsUnique.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transferMatrixExistsUnique : Phi44.TransferMatrix.ExistsUnique.Stmt :=
  Phi44.Proofs.transferMatrixExistsUnique_of
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.hsInverseOfClassical
    Phi44.Proofs.gibbsLawExpMoments

end
