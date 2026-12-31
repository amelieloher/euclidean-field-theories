module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.Closed.ProofsCorrectorResponseBridge
import Phi44.Proofs.Closed.ProofsHResolventExistsUnique
import Phi44.Proofs.Closed.ProofsKernelTorus
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsTorusSectorResponseBridge
import Phi44.Proofs.S1314.Columns
import Phi44.Proofs.S1314.TorusExist

/-!
# `Phi44.Proofs.corrector`

The conditional proof `Phi44.Proofs.corrector_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.Corrector.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.corrector : Phi44.Corrector.Stmt :=
  Phi44.Proofs.corrector_of
    Phi44.Proofs.oneFormIdentity
    Phi44.Proofs.hResolventExistsUnique
    Phi44.Proofs.correctorResponseBridge
    Phi44.Proofs.torusSectorResponseBridge
    Phi44.Proofs.kernelTorus
    Phi44.Proofs.torusLangevinExists
    Phi44.Proofs.responseFamilyExistsUnique

end
