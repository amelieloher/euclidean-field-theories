module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataDensity
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMass
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMoments
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataSymmetry
import Phi44Eps.Proofs.Closed.ProofsLimitCovariance
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceClose
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceMass
import Phi44Eps.Proofs.Closed.ProofsSpreadLawTransform
import Phi44Eps.Proofs.S1112.CovarianceFlow.Main

/-!
# `Phi44Eps.Proofs.cutoffCovarianceFlow`

The conditional proof `Phi44Eps.Proofs.cutoffCovarianceFlow_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CutoffCovarianceFlow.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.cutoffCovarianceFlow : Phi44Eps.CutoffCovarianceFlow.Stmt :=
  Phi44Eps.Proofs.cutoffCovarianceFlow_of
    Phi44Eps.Proofs.shiftedCovarianceMass
    Phi44Eps.Proofs.shiftedCovarianceClose
    Phi44Eps.Proofs.spreadLawTransform
    Phi44Eps.Proofs.cutoffFixedPointDataMass
    Phi44Eps.Proofs.cutoffFixedPointDataMoments
    Phi44Eps.Proofs.cutoffFixedPointDataDensity
    Phi44Eps.Proofs.cutoffFixedPointDataSymmetry
    Phi44Eps.Proofs.cutoffFixedPointDataFlow
    Phi44Eps.Proofs.limitCovariance

end
