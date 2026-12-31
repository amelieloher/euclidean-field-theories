module

public import Phi44Eps.Statements.S17.Induction
import Phi44Eps.Proofs.Closed.ProofsUpperJunction
import Phi44Eps.Proofs.S17.Induction.Main
import Phi44Eps.Proofs.S17.Lower.Main

/-!
# `Phi44Eps.Proofs.costInverseMobility`

The conditional proof `Phi44Eps.Proofs.costInverseMobility_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CostInverseMobility.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.costInverseMobility : Phi44Eps.CostInverseMobility.Stmt :=
  Phi44Eps.Proofs.costInverseMobility_of
    Phi44Eps.Proofs.upperJunction
    Phi44Eps.Proofs.lowerJunction

end
