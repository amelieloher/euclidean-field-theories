module

public import Phi44.Statements.Foundations.P1.Gibbs
import Phi44.Proofs.Closed.ProofsExtremalMeasures
import Phi44.Proofs.P1.Tempered

/-!
# `Phi44.Proofs.plusStateExistsUnique`

The conditional proof `Phi44.Proofs.plusStateExistsUnique_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.PlusStateExistsUnique.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.plusStateExistsUnique : Phi44.PlusStateExistsUnique.Stmt :=
  Phi44.Proofs.plusStateExistsUnique_of
    Phi44.Proofs.extremalMeasures

end
