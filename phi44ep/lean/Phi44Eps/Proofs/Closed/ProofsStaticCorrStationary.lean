module

public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.S18A.Stationary.Main

/-!
# `Phi44Eps.Proofs.staticCorrStationary`

The conditional proof `Phi44Eps.Proofs.staticCorrStationary_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.StaticCorrStationary.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.staticCorrStationary : Phi44Eps.StaticCorrStationary.Stmt :=
  Phi44Eps.Proofs.staticCorrStationary_of
    Phi44Eps.Proofs.fixedPointUniquenessFunctional

end
