module

public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.P1.TunedFlow

/-!
# `Phi44.Proofs.tunedFlowExists`

The conditional proof `Phi44.Proofs.tunedFlowExists_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TunedFlowExists.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.tunedFlowExists : Phi44.TunedFlowExists.Stmt :=
  Phi44.Proofs.tunedFlowExists_of
    Phi44.Proofs.tunedMass
    Phi44.Proofs.criticalFlow

end
