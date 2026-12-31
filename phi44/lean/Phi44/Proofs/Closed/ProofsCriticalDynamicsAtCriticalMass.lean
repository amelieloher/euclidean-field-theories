module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.Closed.ProofsCriticalDynamicsSupBound
import Phi44.Proofs.Closed.ProofsCriticalDynamicsTorusLimit
import Phi44.Proofs.Closed.ProofsCriticalLangevinExists
import Phi44.Proofs.Closed.ProofsCriticalLangevinStationaryReversible
import Phi44.Proofs.Closed.ProofsCriticalLangevinUnique
import Phi44.Proofs.S1314.Assemble

/-!
# `Phi44.Proofs.criticalDynamicsAtCriticalMass`

The conditional proof `Phi44.Proofs.criticalDynamicsAtCriticalMass_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalDynamicsAtCriticalMass.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalDynamicsAtCriticalMass : Phi44.CriticalDynamicsAtCriticalMass.Stmt :=
  Phi44.Proofs.criticalDynamicsAtCriticalMass_of
    Phi44.Proofs.criticalLangevinExists
    Phi44.Proofs.criticalLangevinUnique
    Phi44.Proofs.criticalLangevinStationaryReversible
    Phi44.Proofs.criticalDynamicsSupBound
    Phi44.Proofs.criticalDynamicsTorusLimit

end
