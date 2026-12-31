module

public import Phi44Eps.Statements.S17.GoodRates
import Phi44Eps.Proofs.S17.Good.Rates
import Phi44Eps.Proofs.S17.Lower.Main

/-!
# `Phi44Eps.Proofs.goodRateBounds`

The conditional proof `Phi44Eps.Proofs.goodRateBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.GoodRateBounds.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.goodRateBounds : Phi44Eps.GoodRateBounds.Stmt :=
  Phi44Eps.Proofs.goodRateBounds_of
    Phi44Eps.Proofs.lowerJunction

end
