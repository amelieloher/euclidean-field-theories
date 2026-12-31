module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Closed.ProofsCriticalCostComparison
import Phi44Eps.Proofs.Closed.ProofsUncutRate
import Phi44Eps.Proofs.S18A.Spins.Mobility

/-!
# `Phi44Eps.Proofs.spinDynamicsCostMobility`

The conditional proof `Phi44Eps.Proofs.spinDynamicsCostMobility_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.SpinDynamicsCost.partMobility.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.spinDynamicsCostMobility : Phi44Eps.SpinDynamicsCost.partMobility.Stmt :=
  Phi44Eps.Proofs.spinDynamicsCostMobility_of
    Phi44Eps.Proofs.uncutRate
    Phi44Eps.Proofs.criticalCostComparison

end
