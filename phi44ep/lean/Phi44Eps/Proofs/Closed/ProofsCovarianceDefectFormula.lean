module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Phi44Eps.Proofs.Closed.ProofsCloseTwoPoints
import Phi44Eps.Proofs.Closed.ProofsCutoffCovarianceFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataDensity
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMass
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMoments
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataSymmetry
import Phi44Eps.Proofs.Closed.ProofsFixedShapeLeading
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceClose
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceMass
import Phi44Eps.Proofs.Closed.ProofsSpreadLawTransform
import Phi44Eps.Proofs.Closed.ProofsSpreadLossOfMemory
import Phi44Eps.Proofs.S1112.Bounds.Formula

/-!
# `Phi44Eps.Proofs.covarianceDefectFormula`

The conditional proof `Phi44Eps.Proofs.covarianceDefectFormula_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CovarianceDefectFormula.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.covarianceDefectFormula : Phi44Eps.CovarianceDefectFormula.Stmt :=
  Phi44Eps.Proofs.covarianceDefectFormula_of
    Phi44Eps.Proofs.closeTwoPoints
    Phi44Eps.Proofs.spreadLossOfMemory
    Phi44Eps.Proofs.cutoffCovarianceFlow
    Phi44Eps.Proofs.shiftedCovarianceMass
    Phi44Eps.Proofs.shiftedCovarianceClose
    Phi44Eps.Proofs.spreadLawTransform
    Phi44Eps.Proofs.fixedShapeLeading
    Phi44Eps.Proofs.cutoffFixedPointDataFlow
    Phi44Eps.Proofs.cutoffFixedPointDataMass
    Phi44Eps.Proofs.cutoffFixedPointDataMoments
    Phi44Eps.Proofs.cutoffFixedPointDataSymmetry
    Phi44Eps.Proofs.cutoffFixedPointDataDensity

end
