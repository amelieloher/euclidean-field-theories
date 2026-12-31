module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessDerivatives
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessShapes
import Phi44Eps.Proofs.S10.Data.Invariance

/-!
# `Phi44Eps.Proofs.fixedPointLimitsInvariance`

The conditional proof `Phi44Eps.Proofs.fixedPointLimitsInvariance_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointLimits.partInvariance.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointLimitsInvariance : Phi44Eps.FixedPointLimits.partInvariance.Stmt :=
  Phi44Eps.Proofs.fixedPointLimitsInvariance_of
    Phi44Eps.Proofs.fixedPointUniquenessFunctional
    Phi44Eps.Proofs.fixedPointUniquenessShapes
    Phi44Eps.Proofs.fixedPointUniquenessDerivatives
    Phi44Eps.Proofs.fixedPointCumulants
    Phi44Eps.Proofs.criticalLawDecay

end
