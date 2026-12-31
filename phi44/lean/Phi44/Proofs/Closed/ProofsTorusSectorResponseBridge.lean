module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.Closed.ProofsHResolventExistsUnique
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.S1314.Bridge

/-!
# `Phi44.Proofs.torusSectorResponseBridge`

The conditional proof `Phi44.Proofs.torusSectorResponseBridge_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TorusSectorResponseBridge.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.torusSectorResponseBridge : Phi44.TorusSectorResponseBridge.Stmt :=
  Phi44.Proofs.torusSectorResponseBridge_of
    Phi44.Proofs.hResolventExistsUnique
    Phi44.Proofs.oneFormIdentity

end
