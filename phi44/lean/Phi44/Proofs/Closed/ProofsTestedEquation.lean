module

public import Phi44.Statements.S12.TestedEquation
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsConditionalChainRule
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsForwardDomination
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsLiftGradientWeak
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.SpinPot
import Phi44.Proofs.S12.Testing

/-!
# `Phi44.Proofs.testedEquation`

The conditional proof `Phi44.Proofs.testedEquation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TestedEquation.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.testedEquation : Phi44.TestedEquation.Stmt :=
  Phi44.Proofs.testedEquation_of
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.liftGradientWeak
    Phi44.Proofs.conditionalChainRule
    Phi44.Proofs.flowExports
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.forwardDomination
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowDomain
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.spinPotentialRegular

end
