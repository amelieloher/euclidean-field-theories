module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsInvariance
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsLipschitz
import Phi44Eps.Proofs.Closed.ProofsFixedPointRate
import Phi44Eps.Proofs.S1112.Coupling.Main

/-!
# `Phi44Eps.Proofs.observationCoupling`

The conditional proof `Phi44Eps.Proofs.observationCoupling_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ObservationCoupling.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.observationCoupling : Phi44Eps.ObservationCoupling.Stmt :=
  Phi44Eps.Proofs.observationCoupling_of
    Phi44Eps.Proofs.fixedPointRate
    Phi44Eps.Proofs.fixedPointLimitsLipschitz
    Phi44Eps.Proofs.fixedPointLimitsInvariance

end
