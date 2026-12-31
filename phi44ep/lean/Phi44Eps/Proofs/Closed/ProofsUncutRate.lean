module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Closed.ProofsCostComparison
import Phi44Eps.Proofs.Closed.ProofsCostInverseMobility
import Phi44Eps.Proofs.Closed.ProofsCriticalCostComparison
import Phi44Eps.Proofs.S18A.Uncut.Main

/-!
# `Phi44Eps.Proofs.uncutRate`

The conditional proof `Phi44Eps.Proofs.uncutRate_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.UncutRate.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.uncutRate : Phi44Eps.UncutRate.Stmt :=
  Phi44Eps.Proofs.uncutRate_of
    Phi44Eps.Proofs.costInverseMobility
    Phi44Eps.Proofs.criticalCostComparison
    Phi44Eps.Proofs.costComparison

end
