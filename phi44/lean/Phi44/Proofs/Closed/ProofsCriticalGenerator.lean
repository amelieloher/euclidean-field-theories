module

public import Phi44.Statements.S1314.Generator
import Phi44.Proofs.Closed.ProofsCriticalDynamicsSupBound
import Phi44.Proofs.Closed.ProofsCriticalGradientClosable
import Phi44.Proofs.Closed.ProofsCriticalLangevinExists
import Phi44.Proofs.Closed.ProofsCriticalLangevinStationaryReversible
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.P1.Walk
import Phi44.Proofs.S1314.Generator

/-!
# `Phi44.Proofs.criticalGenerator`

The conditional proof `Phi44.Proofs.criticalGenerator_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalGenerator.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalGenerator : Phi44.CriticalGenerator.Stmt :=
  Phi44.Proofs.criticalGenerator_of
    Phi44.Proofs.criticalLangevinExists
    Phi44.Proofs.criticalLangevinStationaryReversible
    Phi44.Proofs.criticalGradientClosable
    Phi44.Proofs.criticalDynamicsSupBound
    Phi44.Proofs.walkBounds
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.tunedTori

end
