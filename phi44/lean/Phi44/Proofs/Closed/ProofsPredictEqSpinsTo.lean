module

public import Phi44.Statements.S1314.Source
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.S1314.SpinsTo

/-!
# `Phi44.Proofs.predictEqSpinsTo`

The conditional proof `Phi44.Proofs.predictEqSpinsTo_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.PredictEqSpinsTo.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.predictEqSpinsTo : Phi44.PredictEqSpinsTo.Stmt :=
  Phi44.Proofs.predictEqSpinsTo_of
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination
    Phi44.Proofs.levelLawChain

end
