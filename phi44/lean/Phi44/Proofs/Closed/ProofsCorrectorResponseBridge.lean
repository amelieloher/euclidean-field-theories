module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.Closed.ProofsHResolventExistsUnique
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.S1314.Bridge

/-!
# `Phi44.Proofs.correctorResponseBridge`

The conditional proof `Phi44.Proofs.correctorResponseBridge_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CorrectorResponseBridge.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.correctorResponseBridge : Phi44.CorrectorResponseBridge.Stmt :=
  Phi44.Proofs.correctorResponseBridge_of
    Phi44.Proofs.hResolventExistsUnique
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.oneFormIdentity
    Phi44.Proofs.responseFamilyExistsUnique

end
