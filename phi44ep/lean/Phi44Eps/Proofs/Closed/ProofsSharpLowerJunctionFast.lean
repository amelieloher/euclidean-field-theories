module

public import Phi44Eps.Statements.S17.SharpJunction
import Phi44Eps.Proofs.Closed.ProofsErrorTerms
import Phi44Eps.Proofs.Closed.ProofsGoodRateBounds
import Phi44Eps.Proofs.Closed.ProofsResponseSaturation
import Phi44Eps.Proofs.S17.Lower.Main
import Phi44Eps.Proofs.S17.Sharp.Main

/-!
# `Phi44Eps.Proofs.sharpLowerJunctionFast`

The conditional proof `Phi44Eps.Proofs.sharpLowerJunctionFast_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.SharpLowerJunction.partFast.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.sharpLowerJunctionFast : Phi44Eps.SharpLowerJunction.partFast.Stmt :=
  Phi44Eps.Proofs.sharpLowerJunctionFast_of
    Phi44Eps.Proofs.goodRateBounds
    Phi44Eps.Proofs.errorTerms
    Phi44Eps.Proofs.responseSaturation
    Phi44Eps.Proofs.lowerJunction

end
