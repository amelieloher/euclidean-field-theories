module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsInvariance
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsLipschitz
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsStationary
import Phi44Eps.Proofs.S10.Limits.Main

/-!
# `Phi44Eps.Proofs.fixedPointLimits`

The conditional proof `Phi44Eps.Proofs.fixedPointLimits_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointLimits.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointLimits : Phi44Eps.FixedPointLimits.Stmt :=
  Phi44Eps.Proofs.fixedPointLimits_of
    Phi44Eps.Proofs.fixedPointLimitsInvariance
    Phi44Eps.Proofs.fixedPointCumulants
    Phi44Eps.Proofs.fixedPointLimitsStationary
    Phi44Eps.Proofs.fixedPointLimitsLipschitz

end
