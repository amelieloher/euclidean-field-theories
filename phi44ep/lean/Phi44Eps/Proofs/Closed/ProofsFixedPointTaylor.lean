module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessDerivatives
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessShapes
import Phi44Eps.Proofs.S10.Lipschitz.Taylor

/-!
# `Phi44Eps.Proofs.fixedPointTaylor`

The conditional proof `Phi44Eps.Proofs.fixedPointTaylor_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointTaylor.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointTaylor : Phi44Eps.FixedPointTaylor.Stmt :=
  Phi44Eps.Proofs.fixedPointTaylor_of
    Phi44Eps.Proofs.fixedPointUniquenessFunctional
    Phi44Eps.Proofs.fixedPointUniquenessShapes
    Phi44Eps.Proofs.fixedPointUniquenessDerivatives
    Phi44Eps.Proofs.fixedPointCumulants

end
