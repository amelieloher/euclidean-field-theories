module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsConditionalLinkBounds
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsTransferMatrixOneSitePotential
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.RevDom
import Phi44.Proofs.S12.SpinPot

/-!
# `Phi44.Proofs.reverseLinkDomain`

The conditional proof `Phi44.Proofs.reverseLinkDomain_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ReverseLinkDomain.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.reverseLinkDomain : Phi44.ReverseLinkDomain.Stmt :=
  Phi44.Proofs.reverseLinkDomain_of
    Phi44.Proofs.conditionalLinkBounds
    Phi44.Proofs.chainDomination
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.transferMatrixOneSitePotential
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowDomain

end
