module

public import Phi44Eps.Statements.S9.LinearEquation
import Phi44Eps.Proofs.Closed.ProofsLinearEquationTwoLaws
import Phi44Eps.Proofs.S9.LinearLoss.Main

/-!
# `Phi44Eps.Proofs.linearEquationLoss`

The conditional proof `Phi44Eps.Proofs.linearEquationLoss_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LinearEquation.partLoss.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.linearEquationLoss : Phi44Eps.LinearEquation.partLoss.Stmt :=
  Phi44Eps.Proofs.linearEquationLoss_of
    Phi44Eps.Proofs.linearEquationTwoLaws

end
