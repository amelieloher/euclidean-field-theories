module

public import Phi44.Statements.Foundations.S9.SumOfLevelField
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.S9.SumY

/-!
# `Phi44.Proofs.sumOfLevelField`

The conditional proof `Phi44.Proofs.sumOfLevelField_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.SumOfLevelField.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.sumOfLevelField : Phi44.SumOfLevelField.Stmt :=
  Phi44.Proofs.sumOfLevelField_of
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.flowDomain

end
