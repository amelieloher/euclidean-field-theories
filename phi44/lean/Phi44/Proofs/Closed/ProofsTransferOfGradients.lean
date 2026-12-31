module

public import Phi44.Statements.S12.TransferOfGradients
import Phi44.Proofs.Closed.ProofsBochnerIdentity
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsBrascampLieb
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsConditionalChainRule
import Phi44.Proofs.Closed.ProofsConditionalLinkBounds
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsReverseLinkDomain
import Phi44.Proofs.Closed.ProofsTransferMatrixOneSitePotential
import Phi44.Proofs.Closed.ProofsTransferMeanSquare
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S12.SpinPot
import Phi44.Proofs.S12.Transfers

/-!
# `Phi44.Proofs.transferOfGradients`

The conditional proof `Phi44.Proofs.transferOfGradients_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransferOfGradients.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transferOfGradients : Phi44.TransferOfGradients.Stmt :=
  Phi44.Proofs.transferOfGradients_of
    Phi44.Proofs.transferMeanSquare
    Phi44.Proofs.conditionalLinkBounds
    Phi44.Proofs.conditionalChainRule
    Phi44.Proofs.liftLaw
    Phi44.Proofs.bochnerIdentity
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.brascampLieb
    Phi44.Proofs.schurTest
    Phi44.Proofs.tunedMass
    Phi44.Proofs.transferMatrixOneSitePotential
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.chainDomination
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.reverseLinkDomain
    Phi44.Proofs.flowDomain

end
