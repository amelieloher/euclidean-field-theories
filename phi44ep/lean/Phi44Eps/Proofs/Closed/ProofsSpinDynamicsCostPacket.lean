module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Closed.ProofsCriticalCostComparison
import Phi44Eps.Proofs.Closed.ProofsUncutRate
import Phi44Eps.Proofs.S18A.Spins.Packet

/-!
# `Phi44Eps.Proofs.spinDynamicsCostPacket`

The conditional proof `Phi44Eps.Proofs.spinDynamicsCostPacket_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.SpinDynamicsCost.partPacket.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.spinDynamicsCostPacket : Phi44Eps.SpinDynamicsCost.partPacket.Stmt :=
  Phi44Eps.Proofs.spinDynamicsCostPacket_of
    Phi44Eps.Proofs.uncutRate
    Phi44Eps.Proofs.criticalCostComparison

end
