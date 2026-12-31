module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessDerivatives
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessShapes
import Phi44Eps.Proofs.S10.Data.Data

/-!
# `Phi44Eps.Proofs.fixedPointData`

The conditional proof `Phi44Eps.Proofs.fixedPointData_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointData.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointData : Phi44Eps.FixedPointData.Stmt :=
  Phi44Eps.Proofs.fixedPointData_of
    Phi44Eps.Proofs.fixedPointUniquenessFunctional
    Phi44Eps.Proofs.fixedPointUniquenessShapes
    Phi44Eps.Proofs.fixedPointUniquenessDerivatives
    Phi44Eps.Proofs.fixedPointCumulants
    Phi44Eps.Proofs.criticalLawDecay

end
