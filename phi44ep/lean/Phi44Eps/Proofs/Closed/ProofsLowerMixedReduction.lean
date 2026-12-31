module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Closed.ProofsLowerSquareSize
import Phi44Eps.Proofs.S20.Reduction.Main

/-!
# `Phi44Eps.Proofs.lowerMixedReduction`

The conditional proof `Phi44Eps.Proofs.lowerMixedReduction_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerMixedReduction.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerMixedReduction : Phi44Eps.LowerMixedReduction.Stmt :=
  Phi44Eps.Proofs.lowerMixedReduction_of
    Phi44Eps.Proofs.lowerSquareSize

end
