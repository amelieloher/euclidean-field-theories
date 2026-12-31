module

public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.Closed.ProofsCostInverseMobility
import Phi44Eps.Proofs.Closed.ProofsLowerJunctionEveryRate
import Phi44Eps.Proofs.S18A.Block.Main

/-!
# `Phi44Eps.Proofs.blockCost`

The conditional proof `Phi44Eps.Proofs.blockCost_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.BlockCost.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.blockCost : Phi44Eps.BlockCost.Stmt :=
  Phi44Eps.Proofs.blockCost_of
    Phi44Eps.Proofs.costInverseMobility
    Phi44Eps.Proofs.lowerJunctionEveryRate

end
