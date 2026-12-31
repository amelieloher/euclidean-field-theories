module

public import Phi44.Statements.P1b.FiniteLength
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalLangevinExists
import Phi44.Proofs.Closed.ProofsFiniteLengthRatio
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.P1.Noise
import Phi44.Proofs.P1.Ratio

/-!
# `Phi44.Proofs.finiteLengthStiffnessMobility`

The conditional proof `Phi44.Proofs.finiteLengthStiffnessMobility_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FiniteLengthStiffnessMobility.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.finiteLengthStiffnessMobility : Phi44.FiniteLengthStiffnessMobility.Stmt :=
  Phi44.Proofs.finiteLengthStiffnessMobility_of
    Phi44.Proofs.finiteLengthRatio
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.tunedFlowExists
    Phi44.Proofs.criticalLangevinExists
    Phi44.Proofs.latticeNoiseWithInitialField

end
