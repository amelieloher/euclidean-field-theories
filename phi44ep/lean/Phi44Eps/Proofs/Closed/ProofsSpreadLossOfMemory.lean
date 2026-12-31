module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataDensity
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMass
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMoments
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataSymmetry
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceClose
import Phi44Eps.Proofs.Closed.ProofsSpreadLawTransform
import Phi44Eps.Proofs.S1112.Close.Memory

/-!
# `Phi44Eps.Proofs.spreadLossOfMemory`

The conditional proof `Phi44Eps.Proofs.spreadLossOfMemory_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.SpreadLossOfMemory.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.spreadLossOfMemory : Phi44Eps.SpreadLossOfMemory.Stmt :=
  Phi44Eps.Proofs.spreadLossOfMemory_of
    Phi44Eps.Proofs.shiftedCovarianceClose
    Phi44Eps.Proofs.spreadLawTransform
    Phi44Eps.Proofs.cutoffFixedPointDataFlow
    Phi44Eps.Proofs.cutoffFixedPointDataMoments
    Phi44Eps.Proofs.cutoffFixedPointDataDensity
    Phi44Eps.Proofs.cutoffFixedPointDataSymmetry
    Phi44Eps.Proofs.cutoffFixedPointDataMass

end
