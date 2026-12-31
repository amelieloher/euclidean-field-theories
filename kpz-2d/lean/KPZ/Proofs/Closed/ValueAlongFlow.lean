module

public import KPZ.Statements.Sec05.Value
import KPZ.Proofs.Closed.FoundationsValueDrift
import KPZ.Proofs.Sec05.Value

/-!
# `KPZ.valueAlongFlow`

The conditional proof `KPZ.valueAlongFlow_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.ValueAlongFlow.Stmt`, without hypotheses. -/
theorem KPZ.valueAlongFlow : KPZ.ValueAlongFlow.Stmt :=
  KPZ.valueAlongFlow_of
    KPZ.Foundations.valueDrift

end
