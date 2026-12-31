module

public import Phi44.Statements.S12.Integration
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.S12.OneForm

/-!
# `Phi44.Proofs.oneFormIdentity`

The conditional proof `Phi44.Proofs.oneFormIdentity_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.OneFormIdentity.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.oneFormIdentity : Phi44.OneFormIdentity.Stmt :=
  Phi44.Proofs.oneFormIdentity_of
    Phi44.Proofs.flowDomain

end
