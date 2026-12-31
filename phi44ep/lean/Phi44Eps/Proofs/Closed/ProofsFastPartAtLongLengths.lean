module

public import Phi44Eps.Statements.S17.FastPart
import Phi44Eps.Proofs.Closed.ProofsSharpLowerJunctionFast
import Phi44Eps.Proofs.Closed.ProofsSharpLowerJunctionGradient
import Phi44Eps.Proofs.Closed.ProofsSharpLowerJunctionResponse
import Phi44Eps.Proofs.S17.Long.Main

/-!
# `Phi44Eps.Proofs.fastPartAtLongLengths`

The conditional proof `Phi44Eps.Proofs.fastPartAtLongLengths_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FastPartAtLongLengths.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fastPartAtLongLengths : Phi44Eps.FastPartAtLongLengths.Stmt :=
  Phi44Eps.Proofs.fastPartAtLongLengths_of
    Phi44Eps.Proofs.sharpLowerJunctionResponse
    Phi44Eps.Proofs.sharpLowerJunctionGradient
    Phi44Eps.Proofs.sharpLowerJunctionFast

end
