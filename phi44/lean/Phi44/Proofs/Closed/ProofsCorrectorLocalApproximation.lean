module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.Closed.ProofsCorrectorResponseBridge
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsHResolventExistsUnique
import Phi44.Proofs.Closed.ProofsKernelTorus
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.P1.Walk
import Phi44.Proofs.S1314.LocalApprox
import Phi44.Proofs.S1314.TorusExist
import Phi44.Proofs.S1314.TorusLaw
import Phi44.Proofs.S1314.TorusRevClosed

/-!
# `Phi44.Proofs.correctorLocalApproximation`

The conditional proof `Phi44.Proofs.correctorLocalApproximation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CorrectorLocalApproximation.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.correctorLocalApproximation : Phi44.CorrectorLocalApproximation.Stmt :=
  Phi44.Proofs.correctorLocalApproximation_of
    Phi44.Proofs.walkBounds
    Phi44.Proofs.kernelTorus
    Phi44.Proofs.correctorResponseBridge
    Phi44.Proofs.hResolventExistsUnique
    Phi44.Proofs.oneFormIdentity
    Phi44.Proofs.torusLangevinExists
    Phi44.Proofs.torusLangevinUniqueLaw
    Phi44.Proofs.torusLangevinStationaryReversible
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.tunedTori

end
