module

public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsConditionalExpectationGradient
import Phi44.Proofs.Closed.ProofsConditionalLinkBounds
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsHelfferSjostrandCovariance
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsReverseLinkDomain
import Phi44.Proofs.Closed.ProofsTransferMatrixSmoothInParameters
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.EChain
import Phi44.Proofs.S12.SpinPot

/-!
# `Phi44.Proofs.conditionalChainRule`

The conditional proof `Phi44.Proofs.conditionalChainRule_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ConditionalChainRule.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.conditionalChainRule : Phi44.ConditionalChainRule.Stmt :=
  Phi44.Proofs.conditionalChainRule_of
    Phi44.Proofs.conditionalExpectationGradient
    Phi44.Proofs.helfferSjostrandCovariance
    Phi44.Proofs.transferMatrixSmoothInParameters
    Phi44.Proofs.chainDomination
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.reverseLinkDomain
    Phi44.Proofs.conditionalLinkBounds
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowDomain

end
