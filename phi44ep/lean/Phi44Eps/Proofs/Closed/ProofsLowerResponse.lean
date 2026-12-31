module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Closed.ProofsLowerSquareSize
import Phi44Eps.Proofs.S20.Response.Response

/-!
# `Phi44Eps.Proofs.lowerResponse`

The conditional proof `Phi44Eps.Proofs.lowerResponse_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerResponse.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerResponse : Phi44Eps.LowerResponse.Stmt :=
  Phi44Eps.Proofs.lowerResponse_of
    Phi44Eps.Proofs.lowerSquareSize

end
