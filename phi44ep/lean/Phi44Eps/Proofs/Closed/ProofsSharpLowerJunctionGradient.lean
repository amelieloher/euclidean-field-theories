module

public import Phi44Eps.Statements.S17.SharpJunction
import Phi44Eps.Proofs.Closed.ProofsErrorTerms
import Phi44Eps.Proofs.Closed.ProofsGoodRateBounds
import Phi44Eps.Proofs.Closed.ProofsResponseSaturation
import Phi44Eps.Proofs.S17.Lower.Main
import Phi44Eps.Proofs.S17.Sharp.Main

/-!
# `Phi44Eps.Proofs.sharpLowerJunctionGradient`

The conditional proof `Phi44Eps.Proofs.sharpLowerJunctionGradient_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.SharpLowerJunction.partGradient.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.sharpLowerJunctionGradient : Phi44Eps.SharpLowerJunction.partGradient.Stmt :=
  Phi44Eps.Proofs.sharpLowerJunctionGradient_of
    Phi44Eps.Proofs.goodRateBounds
    Phi44Eps.Proofs.errorTerms
    Phi44Eps.Proofs.responseSaturation
    Phi44Eps.Proofs.lowerJunction

end
