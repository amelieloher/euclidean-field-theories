module

public import Phi44Eps.Statements.S17.Induction
import Phi44Eps.Proofs.Closed.ProofsUpperJunction
import Phi44Eps.Proofs.S17.Induction.Corollary
import Phi44Eps.Proofs.S17.Lower.Main

/-!
# `Phi44Eps.Proofs.lowerJunctionEveryRate`

The conditional proof `Phi44Eps.Proofs.lowerJunctionEveryRate_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerJunctionEveryRate.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerJunctionEveryRate : Phi44Eps.LowerJunctionEveryRate.Stmt :=
  Phi44Eps.Proofs.lowerJunctionEveryRate_of
    Phi44Eps.Proofs.upperJunction
    Phi44Eps.Proofs.lowerJunction

end
