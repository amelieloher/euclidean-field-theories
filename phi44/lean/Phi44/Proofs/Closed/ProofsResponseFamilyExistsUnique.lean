module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.S12.Exist

/-!
# `Phi44.Proofs.responseFamilyExistsUnique`

The conditional proof `Phi44.Proofs.responseFamilyExistsUnique_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ResponseFamily.ExistsUnique.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.responseFamilyExistsUnique : Phi44.ResponseFamily.ExistsUnique.Stmt :=
  Phi44.Proofs.responseFamilyExistsUnique_of
    Phi44.Proofs.flowDomain

end
