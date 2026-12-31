module

public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.S12.Spectral.Response

/-!
# `Phi44.Proofs.responseIdentities`

The conditional proof `Phi44.Proofs.responseIdentities_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ResponseIdentities.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.responseIdentities : Phi44.ResponseIdentities.Stmt :=
  Phi44.Proofs.responseIdentities_of
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.flowDomain

end
