module

public import Phi44.Statements.Foundations.P1b.Dynamics
import Phi44.Proofs.Closed.ProofsCriticalLangevinUnique
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsFreeStateCorrelationsNonnegativeOfLimit
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.P1.DynExist
import Phi44.Proofs.P1.Walk
import Phi44.Proofs.S1314.Noise
import Phi44.Proofs.S1314.TorusExist
import Phi44.Proofs.S1314.TorusLaw
import Phi44.Proofs.S1314.TorusRevClosed

/-!
# `Phi44.Proofs.criticalLangevinStationaryReversible`

The conditional proof `Phi44.Proofs.criticalLangevinStationaryReversible_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalLangevinStationaryReversible.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalLangevinStationaryReversible : Phi44.CriticalLangevinStationaryReversible.Stmt :=
  Phi44.Proofs.criticalLangevinStationaryReversible_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.tunedTori
    Phi44.Proofs.tunedMass
    Phi44.Proofs.tunedFlowExists
    Phi44.Proofs.flowExports
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit
    Phi44.Proofs.torusLangevinExists
    Phi44.Proofs.torusLangevinUniqueLaw
    Phi44.Proofs.torusLangevinStationaryReversible
    Phi44.Proofs.restrictNoiseIsWhite
    Phi44.Proofs.walkBounds
    Phi44.Proofs.criticalLangevinUnique

end
