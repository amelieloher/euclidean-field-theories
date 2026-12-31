module

public import Phi44Eps.Statements.S1314.Isotherm
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointData
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsInvariance
import Phi44Eps.Proofs.Closed.ProofsFixedPointRate
import Phi44Eps.Proofs.Closed.ProofsFixedPointTaylor
import Phi44Eps.Proofs.S1314.Isotherm.Main

/-!
# `Phi44Eps.Proofs.criticalIsotherm`

The conditional proof `Phi44Eps.Proofs.criticalIsotherm_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CriticalIsotherm.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.criticalIsotherm : Phi44Eps.CriticalIsotherm.Stmt :=
  Phi44Eps.Proofs.criticalIsotherm_of
    Phi44Eps.Proofs.fixedPointRate
    Phi44Eps.Proofs.fixedPointData
    Phi44Eps.Proofs.fixedPointTaylor
    Phi44Eps.Proofs.fixedPointLimitsInvariance
    Phi44Eps.Proofs.fixedPointCumulants

end
