module

public import Phi44.Statements.S12.ResponseStep
import Phi44.Proofs.Closed.ProofsAveragedGradients
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsSourceResolvent
import Phi44.Proofs.Closed.ProofsTestedEquation
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransferOfGradients
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S12.SpinPot
import Phi44.Proofs.S12.Step

/-!
# `Phi44.Proofs.responseStep`

The conditional proof `Phi44.Proofs.responseStep_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ResponseStep.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.responseStep : Phi44.ResponseStep.Stmt :=
  Phi44.Proofs.responseStep_of
    Phi44.Proofs.testedEquation
    Phi44.Proofs.transferOfGradients
    Phi44.Proofs.averagedGradients
    Phi44.Proofs.responseComparison
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.sourceResolvent
    Phi44.Proofs.formResolventExistsUnique
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination
    Phi44.Proofs.flowDomain
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.spinPotentialRegular

end
