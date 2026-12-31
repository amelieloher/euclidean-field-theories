module

public import Phi44Eps.Statements.S17.GoodRates
import Phi44Eps.Proofs.S17.Good.Saturation
import Phi44Eps.Proofs.S17.Lower.Main

/-!
# `Phi44Eps.Proofs.responseSaturation`

The conditional proof `Phi44Eps.Proofs.responseSaturation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ResponseSaturation.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.responseSaturation : Phi44Eps.ResponseSaturation.Stmt :=
  Phi44Eps.Proofs.responseSaturation_of
    Phi44Eps.Proofs.lowerJunction

end
