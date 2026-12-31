module

public import Phi44.Statements.S12.Integration
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.Bochner

/-!
# `Phi44.Proofs.bochnerIdentity`

The conditional proof `Phi44.Proofs.bochnerIdentity_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.BochnerIdentity.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.bochnerIdentity : Phi44.BochnerIdentity.Stmt :=
  Phi44.Proofs.bochnerIdentity_of
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowDomain

end
