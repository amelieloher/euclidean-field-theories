module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Closed.ProofsCostInverseMobility
import Phi44Eps.Proofs.S18A.CostComparison.Critical

/-!
# `Phi44Eps.Proofs.criticalCostComparison`

The conditional proof `Phi44Eps.Proofs.criticalCostComparison_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CriticalCostComparison.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.criticalCostComparison : Phi44Eps.CriticalCostComparison.Stmt :=
  Phi44Eps.Proofs.criticalCostComparison_of
    Phi44Eps.Proofs.costInverseMobility

end
