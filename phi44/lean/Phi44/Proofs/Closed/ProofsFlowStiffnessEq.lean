module

public import Phi44.Statements.S1011.Covariance
import Phi44.Proofs.Closed.ProofsCriticalCovariance
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.Foundations.Fnd.Walk.Green
import Phi44.Proofs.S1011.Stiff

/-!
# `Phi44.Proofs.flowStiffnessEq`

The conditional proof `Phi44.Proofs.flowStiffnessEq_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FlowStiffnessEq.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.flowStiffnessEq : Phi44.FlowStiffnessEq.Stmt :=
  Phi44.Proofs.flowStiffnessEq_of
    Phi44.Proofs.criticalCovariance
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.latticeGreenAsymptotics
    Phi44.Proofs.tunedFlowExists

end
