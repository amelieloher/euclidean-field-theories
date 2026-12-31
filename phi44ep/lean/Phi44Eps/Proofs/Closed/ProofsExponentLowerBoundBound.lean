module

public import Phi44Eps.Statements.S20.BlockStatement
import Phi44Eps.Proofs.Closed.ProofsLowerBlockStep
import Phi44Eps.Proofs.S20.Lower.Main

/-!
# `Phi44Eps.Proofs.exponentLowerBoundBound`

The conditional proof `Phi44Eps.Proofs.exponentLowerBoundBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ExponentLowerBound.partBound.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.exponentLowerBoundBound : Phi44Eps.ExponentLowerBound.partBound.Stmt :=
  Phi44Eps.Proofs.exponentLowerBoundBound_of
    Phi44Eps.Proofs.lowerBlockStep

end
