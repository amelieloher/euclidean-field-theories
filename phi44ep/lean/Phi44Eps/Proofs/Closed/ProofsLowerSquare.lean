module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Closed.ProofsLowerSquareSize
import Phi44Eps.Proofs.S20.Square.Main

/-!
# `Phi44Eps.Proofs.lowerSquare`

The conditional proof `Phi44Eps.Proofs.lowerSquare_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerSquare.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerSquare : Phi44Eps.LowerSquare.Stmt :=
  Phi44Eps.Proofs.lowerSquare_of
    Phi44Eps.Proofs.lowerSquareSize

end
