module

public import Phi44.Statements.S12.ResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsAveragedGradients
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseStep
import Phi44.Proofs.Closed.ProofsSourceResolvent
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.CBound
import Phi44.Proofs.S12.Exist.Sector

/-!
# `Phi44.Proofs.responseUpToWavelength`

The conditional proof `Phi44.Proofs.responseUpToWavelength_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ResponseUpToWavelength.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.responseUpToWavelength : Phi44.ResponseUpToWavelength.Stmt :=
  Phi44.Proofs.responseUpToWavelength_of
    Phi44.Proofs.responseStep
    Phi44.Proofs.responseComparison
    Phi44.Proofs.averagedGradients
    Phi44.Proofs.sourceResolvent
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowDomain
    Phi44.Proofs.formResolventExistsUnique

end
