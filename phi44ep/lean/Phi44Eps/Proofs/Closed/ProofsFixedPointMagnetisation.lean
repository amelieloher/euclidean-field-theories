module

public import Phi44Eps.Statements.S1314.Isotherm
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointData
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsInvariance
import Phi44Eps.Proofs.Closed.ProofsFixedPointRate
import Phi44Eps.Proofs.Closed.ProofsFixedPointTaylor
import Phi44Eps.Proofs.S1314.Isotherm.FixedPoint

/-!
# `Phi44Eps.Proofs.fixedPointMagnetisation`

The conditional proof `Phi44Eps.Proofs.fixedPointMagnetisation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointMagnetisation.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointMagnetisation : Phi44Eps.FixedPointMagnetisation.Stmt :=
  Phi44Eps.Proofs.fixedPointMagnetisation_of
    Phi44Eps.Proofs.fixedPointRate
    Phi44Eps.Proofs.fixedPointData
    Phi44Eps.Proofs.fixedPointTaylor
    Phi44Eps.Proofs.fixedPointLimitsInvariance
    Phi44Eps.Proofs.fixedPointCumulants

end
