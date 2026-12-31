module

public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.S18A.Stationary.Main

/-!
# `Phi44Eps.Proofs.frozenCorrStationary`

The conditional proof `Phi44Eps.Proofs.frozenCorrStationary_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FrozenCorrStationary.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.frozenCorrStationary : Phi44Eps.FrozenCorrStationary.Stmt :=
  Phi44Eps.Proofs.frozenCorrStationary_of
    Phi44Eps.Proofs.fixedPointUniquenessFunctional

end
