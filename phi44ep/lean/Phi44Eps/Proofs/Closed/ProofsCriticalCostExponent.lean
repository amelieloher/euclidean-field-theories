module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Closed.ProofsBlockCost
import Phi44Eps.Proofs.Closed.ProofsCostComparison
import Phi44Eps.Proofs.Closed.ProofsCriticalCostComparison
import Phi44Eps.Proofs.Closed.ProofsStaticCorrStationary
import Phi44Eps.Proofs.S18A.CriticalCost.Main

/-!
# `Phi44Eps.Proofs.criticalCostExponent`

The conditional proof `Phi44Eps.Proofs.criticalCostExponent_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CriticalCostExponent.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.criticalCostExponent : Phi44Eps.CriticalCostExponent.Stmt :=
  Phi44Eps.Proofs.criticalCostExponent_of
    Phi44Eps.Proofs.criticalCostComparison
    Phi44Eps.Proofs.costComparison
    Phi44Eps.Proofs.blockCost
    Phi44Eps.Proofs.staticCorrStationary

end
