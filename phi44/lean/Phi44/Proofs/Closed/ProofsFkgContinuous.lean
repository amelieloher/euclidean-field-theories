module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.FKG

/-!
# `Phi44.Proofs.fkgContinuous`

The conditional proof `Phi44.Proofs.fkgContinuous_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FKGContinuous.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.fkgContinuous : Phi44.FKGContinuous.Stmt :=
  Phi44.Proofs.fkgContinuous_of
    Phi44.Proofs.dataGibbsIsProbability

end
