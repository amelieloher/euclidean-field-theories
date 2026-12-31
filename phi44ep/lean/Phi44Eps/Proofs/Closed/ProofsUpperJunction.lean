module

public import Phi44Eps.Statements.S17.Induction
import Phi44Eps.Proofs.Closed.ProofsFastPartAtLongLengths
import Phi44Eps.Proofs.Closed.ProofsSharpLowerJunctionFast
import Phi44Eps.Proofs.Closed.ProofsSharpLowerJunctionResponse
import Phi44Eps.Proofs.Closed.ProofsUpperJunctionCell
import Phi44Eps.Proofs.S17.Junction.Main

/-!
# `Phi44Eps.Proofs.upperJunction`

The conditional proof `Phi44Eps.Proofs.upperJunction_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.UpperJunction.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.upperJunction : Phi44Eps.UpperJunction.Stmt :=
  Phi44Eps.Proofs.upperJunction_of
    Phi44Eps.Proofs.upperJunctionCell
    Phi44Eps.Proofs.fastPartAtLongLengths
    Phi44Eps.Proofs.sharpLowerJunctionFast
    Phi44Eps.Proofs.sharpLowerJunctionResponse

end
