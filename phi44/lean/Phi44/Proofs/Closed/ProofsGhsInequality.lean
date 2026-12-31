module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.GHS

/-!
# `Phi44.Proofs.ghsInequality`

The conditional proof `Phi44.Proofs.ghsInequality_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GHSInequality.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.ghsInequality : Phi44.GHSInequality.Stmt :=
  Phi44.Proofs.ghsInequality_of
    Phi44.Proofs.dataGibbsIsProbability

end
