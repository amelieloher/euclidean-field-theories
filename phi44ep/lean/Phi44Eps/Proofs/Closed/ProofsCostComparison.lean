module

public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.Closed.ProofsCostInverseMobility
import Phi44Eps.Proofs.S18A.CostComparison.Torus

/-!
# `Phi44Eps.Proofs.costComparison`

The conditional proof `Phi44Eps.Proofs.costComparison_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CostComparison.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.costComparison : Phi44Eps.CostComparison.Stmt :=
  Phi44Eps.Proofs.costComparison_of
    Phi44Eps.Proofs.costInverseMobility

end
