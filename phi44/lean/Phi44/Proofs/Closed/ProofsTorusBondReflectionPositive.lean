module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.RP

/-!
# `Phi44.Proofs.torusBondReflectionPositive`

The conditional proof `Phi44.Proofs.torusBondReflectionPositive_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TorusBondReflectionPositive.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.torusBondReflectionPositive : Phi44.TorusBondReflectionPositive.Stmt :=
  Phi44.Proofs.torusBondReflectionPositive_of
    Phi44.Proofs.dataGibbsIsProbability

end
