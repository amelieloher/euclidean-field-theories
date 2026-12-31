module

public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Closed.HighValueAtNewMax
import KPZ.Proofs.Sec09a.AfterNewMax

/-!
# `KPZ.afterNewMax`

The conditional proof `KPZ.afterNewMax_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.AfterNewMax.Stmt`, without hypotheses. -/
theorem KPZ.afterNewMax : KPZ.AfterNewMax.Stmt :=
  KPZ.afterNewMax_of
    KPZ.highValueAtNewMax

end
