module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S12.Dom

/-!
# `Phi44.Proofs.forwardDomination`

The conditional proof `Phi44.Proofs.forwardDomination_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ForwardDomination.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.forwardDomination : Phi44.ForwardDomination.Stmt :=
  Phi44.Proofs.forwardDomination_of
    Phi44.Proofs.flowDomain
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.liftLaw

end
