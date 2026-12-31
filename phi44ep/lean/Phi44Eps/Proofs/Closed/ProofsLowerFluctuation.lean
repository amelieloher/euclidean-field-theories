module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Closed.ProofsLowerSquareSize
import Phi44Eps.Proofs.S20.Response.Fluctuation

/-!
# `Phi44Eps.Proofs.lowerFluctuation`

The conditional proof `Phi44Eps.Proofs.lowerFluctuation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerFluctuation.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerFluctuation : Phi44Eps.LowerFluctuation.Stmt :=
  Phi44Eps.Proofs.lowerFluctuation_of
    Phi44Eps.Proofs.lowerSquareSize

end
