module

public import Phi44.Statements.Foundations.P1b.Gradient
import Phi44.Proofs.Closed.ProofsAnalyticity
import Phi44.Proofs.P1.Symbol

/-!
# `Phi44.Proofs.criticalSymbolExpansion`

The conditional proof `Phi44.Proofs.criticalSymbolExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalSymbolExpansion.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalSymbolExpansion : Phi44.CriticalSymbolExpansion.Stmt :=
  Phi44.Proofs.criticalSymbolExpansion_of
    Phi44.Proofs.analyticity

end
