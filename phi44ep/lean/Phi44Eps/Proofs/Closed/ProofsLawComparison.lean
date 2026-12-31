module

public import Phi44Eps.Statements.S10.Comparison
import Phi44Eps.Proofs.Closed.ProofsLinearEquationTwoLaws
import Phi44Eps.Proofs.S10.Compare.Main

/-!
# `Phi44Eps.Proofs.lawComparison`

The conditional proof `Phi44Eps.Proofs.lawComparison_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LawComparison.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lawComparison : Phi44Eps.LawComparison.Stmt :=
  Phi44Eps.Proofs.lawComparison_of
    Phi44Eps.Proofs.linearEquationTwoLaws

end
