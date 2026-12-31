module

public import Phi44Eps.Statements.S17.FastPart
import Phi44Eps.Proofs.Closed.ProofsFastPartAtLongLengths
import Phi44Eps.Proofs.Closed.ProofsSharpLowerJunctionFast
import Phi44Eps.Proofs.Closed.ProofsSharpLowerJunctionResponse
import Phi44Eps.Proofs.S17.Upper.Main

/-!
# `Phi44Eps.Proofs.upperJunctionCell`

The conditional proof `Phi44Eps.Proofs.upperJunctionCell_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.UpperJunctionCell.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.upperJunctionCell : Phi44Eps.UpperJunctionCell.Stmt :=
  Phi44Eps.Proofs.upperJunctionCell_of
    Phi44Eps.Proofs.fastPartAtLongLengths
    Phi44Eps.Proofs.sharpLowerJunctionFast
    Phi44Eps.Proofs.sharpLowerJunctionResponse

end
