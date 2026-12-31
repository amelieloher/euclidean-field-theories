module

public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.Closed.ProofsFixedPointData
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsInvariance
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsStationary
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessShapes
import Phi44Eps.Proofs.S1112.CutoffData.Flow

/-!
# `Phi44Eps.Proofs.cutoffFixedPointDataFlow`

The conditional proof `Phi44Eps.Proofs.cutoffFixedPointDataFlow_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CutoffFixedPointData.partFlow.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.cutoffFixedPointDataFlow : Phi44Eps.CutoffFixedPointData.partFlow.Stmt :=
  Phi44Eps.Proofs.cutoffFixedPointDataFlow_of
    Phi44Eps.Proofs.fixedPointData
    Phi44Eps.Proofs.fixedPointUniquenessShapes
    Phi44Eps.Proofs.fixedPointLimitsStationary
    Phi44Eps.Proofs.fixedPointLimitsInvariance

end
