module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.S12.Dom

/-!
# `Phi44.Proofs.chainDomination`

The conditional proof `Phi44.Proofs.chainDomination_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ChainDomination.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.chainDomination : Phi44.ChainDomination.Stmt :=
  Phi44.Proofs.chainDomination_of
    Phi44.Proofs.flowDomain
    Phi44.Proofs.chainConsistency

end
