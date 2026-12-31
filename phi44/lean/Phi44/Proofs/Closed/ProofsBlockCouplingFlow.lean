module

public import Phi44.Statements.P1.BlockCouplingFlow
import Phi44.Proofs.Closed.ProofsBlockCumulant
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.P1.Four
import Phi44.Proofs.P1.Gibbs

/-!
# `Phi44.Proofs.blockCouplingFlow`

The conditional proof `Phi44.Proofs.blockCouplingFlow_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.BlockCouplingFlow.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.blockCouplingFlow : Phi44.BlockCouplingFlow.Stmt :=
  Phi44.Proofs.blockCouplingFlow_of
    Phi44.Proofs.blockCumulant
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.tunedFlowExists
    Phi44.Proofs.specificationIsProbability

end
