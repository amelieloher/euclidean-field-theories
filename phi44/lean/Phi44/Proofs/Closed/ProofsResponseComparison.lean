module

public import Phi44.Statements.S12.ResponseComparison
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.Spectral

/-!
# `Phi44.Proofs.responseComparison`

The conditional proof `Phi44.Proofs.responseComparison_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ResponseComparison.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.responseComparison : Phi44.ResponseComparison.Stmt :=
  Phi44.Proofs.responseComparison_of
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowDomain

end
