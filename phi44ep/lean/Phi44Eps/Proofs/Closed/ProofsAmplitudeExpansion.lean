module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Phi44Eps.Proofs.Closed.ProofsCovarianceDefectFormula
import Phi44Eps.Proofs.Closed.ProofsCovarianceForcingBound
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataDensity
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMass
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMoments
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataSymmetry
import Phi44Eps.Proofs.Closed.ProofsFixedShapeLeading
import Phi44Eps.Proofs.Closed.ProofsLimitCovariance
import Phi44Eps.Proofs.Closed.ProofsSecondOrderSecondOrderBoundsFourier
import Phi44Eps.Proofs.Closed.ProofsSecondOrderSecondOrderBoundsTail
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceClose
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceMass
import Phi44Eps.Proofs.Closed.ProofsVertexForcingBound
import Phi44Eps.Proofs.S1112.Amplitude.Expansion

/-!
# `Phi44Eps.Proofs.amplitudeExpansion`

The conditional proof `Phi44Eps.Proofs.amplitudeExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.AmplitudeExpansion.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.amplitudeExpansion : Phi44Eps.AmplitudeExpansion.Stmt :=
  Phi44Eps.Proofs.amplitudeExpansion_of
    Phi44Eps.Proofs.SecondOrder.secondOrderBoundsFourier
    Phi44Eps.Proofs.SecondOrder.secondOrderBoundsTail
    Phi44Eps.Proofs.vertexForcingBound
    Phi44Eps.Proofs.covarianceForcingBound
    Phi44Eps.Proofs.covarianceDefectFormula
    Phi44Eps.Proofs.fixedShapeLeading
    Phi44Eps.Proofs.limitCovariance
    Phi44Eps.Proofs.cutoffFixedPointDataMass
    Phi44Eps.Proofs.cutoffFixedPointDataMoments
    Phi44Eps.Proofs.cutoffFixedPointDataSymmetry
    Phi44Eps.Proofs.cutoffFixedPointDataFlow
    Phi44Eps.Proofs.cutoffFixedPointDataDensity
    Phi44Eps.Proofs.shiftedCovarianceMass
    Phi44Eps.Proofs.shiftedCovarianceClose

end
