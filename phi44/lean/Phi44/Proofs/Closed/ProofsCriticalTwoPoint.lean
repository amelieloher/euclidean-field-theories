module

public import Phi44.Statements.P1.CriticalTwoPoint
import Phi44.Proofs.Closed.ProofsCriticalCovariance
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFlowStiffnessEq
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.Foundations.Fnd.Walk.Green
import Phi44.Proofs.P1.Two

/-!
# `Phi44.Proofs.criticalTwoPoint`

The conditional proof `Phi44.Proofs.criticalTwoPoint_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalTwoPoint.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalTwoPoint : Phi44.CriticalTwoPoint.Stmt :=
  Phi44.Proofs.criticalTwoPoint_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.criticalCovariance
    Phi44.Proofs.flowStiffnessEq
    Phi44.Proofs.latticeGreenAsymptotics
    Phi44.Proofs.tunedFlowExists

end
