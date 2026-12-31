module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.S20.SquareSize.Main

/-!
# `Phi44Eps.Proofs.lowerSquareSize`

The conditional proof `Phi44Eps.Proofs.lowerSquareSize_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerSquareSize.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerSquareSize : Phi44Eps.LowerSquareSize.Stmt :=
  Phi44Eps.Proofs.lowerSquareSize_of
    Phi44Eps.Proofs.fixedPointUniquenessFunctional

end
