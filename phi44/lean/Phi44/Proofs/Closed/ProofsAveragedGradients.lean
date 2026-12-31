module

public import Phi44.Statements.S12.AveragedGradients
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsBrascampLieb
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsConditionalChainRule
import Phi44.Proofs.Closed.ProofsConditionalLinkBounds
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsSecondDerivativeLocality
import Phi44.Proofs.Closed.ProofsTransferBounds
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransferMatrixOneSitePotential
import Phi44.Proofs.Closed.ProofsTransferOfGradients
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Phi44.Proofs.S12.Average
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S12.SpinPot

/-!
# `Phi44.Proofs.averagedGradients`

The conditional proof `Phi44.Proofs.averagedGradients_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.AveragedGradients.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.averagedGradients : Phi44.AveragedGradients.Stmt :=
  Phi44.Proofs.averagedGradients_of
    Phi44.Proofs.responseComparison
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.secondDerivativeLocality
    Phi44.Proofs.conditionalChainRule
    Phi44.Proofs.transferOfGradients
    Phi44.Proofs.conditionalLinkBounds
    Phi44.Proofs.transferBounds
    Phi44.Proofs.brascampLieb
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.schurTest
    Phi44.Proofs.tunedMass
    Phi44.Proofs.liftLaw
    Phi44.Proofs.transferMatrixOneSitePotential
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.chainDomination
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.flowDomain
    Phi44.Proofs.transferMatrixExistsUnique

end
