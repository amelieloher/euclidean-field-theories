module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.Closed.ProofsCriticalLangevinStationaryReversible
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.S1314.DynSup

/-!
# `Phi44.Proofs.criticalDynamicsSupBound`

The conditional proof `Phi44.Proofs.criticalDynamicsSupBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalDynamicsSupBound.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalDynamicsSupBound : Phi44.CriticalDynamicsSupBound.Stmt :=
  Phi44.Proofs.criticalDynamicsSupBound_of
    Phi44.Proofs.criticalLangevinStationaryReversible
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.tunedTori

end
