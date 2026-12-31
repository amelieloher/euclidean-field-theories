module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataDensity
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMoments
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataSymmetry
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceClose
import Phi44Eps.Proofs.Closed.ProofsSpreadLawTransform
import Phi44Eps.Proofs.S1112.Close.Main

/-!
# `Phi44Eps.Proofs.closeTwoPoints`

The conditional proof `Phi44Eps.Proofs.closeTwoPoints_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CloseTwoPoints.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.closeTwoPoints : Phi44Eps.CloseTwoPoints.Stmt :=
  Phi44Eps.Proofs.closeTwoPoints_of
    Phi44Eps.Proofs.shiftedCovarianceClose
    Phi44Eps.Proofs.spreadLawTransform
    Phi44Eps.Proofs.cutoffFixedPointDataFlow
    Phi44Eps.Proofs.cutoffFixedPointDataMoments
    Phi44Eps.Proofs.cutoffFixedPointDataDensity
    Phi44Eps.Proofs.cutoffFixedPointDataSymmetry

end
