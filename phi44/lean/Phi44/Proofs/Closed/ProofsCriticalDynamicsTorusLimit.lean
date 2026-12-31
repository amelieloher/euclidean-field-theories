module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.Closed.ProofsCriticalDynamicsSupBound
import Phi44.Proofs.Closed.ProofsCriticalLangevinStationaryReversible
import Phi44.Proofs.P1.Walk
import Phi44.Proofs.S1314.DynLimit
import Phi44.Proofs.S1314.TorusRevClosed

/-!
# `Phi44.Proofs.criticalDynamicsTorusLimit`

The conditional proof `Phi44.Proofs.criticalDynamicsTorusLimit_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalDynamicsTorusLimit.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalDynamicsTorusLimit : Phi44.CriticalDynamicsTorusLimit.Stmt :=
  Phi44.Proofs.criticalDynamicsTorusLimit_of
    Phi44.Proofs.walkBounds
    Phi44.Proofs.torusLangevinStationaryReversible
    Phi44.Proofs.criticalLangevinStationaryReversible
    Phi44.Proofs.criticalDynamicsSupBound

end
