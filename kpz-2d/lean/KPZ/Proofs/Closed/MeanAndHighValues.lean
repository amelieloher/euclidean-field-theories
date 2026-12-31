module

public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sec09a.MeanGrowth

/-!
# `KPZ.meanAndHighValues`

The conditional proof `KPZ.meanAndHighValues_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.MeanAndHighValues.Stmt`, without hypotheses. -/
theorem KPZ.meanAndHighValues : KPZ.MeanAndHighValues.Stmt :=
  KPZ.meanAndHighValues_of
    KPZ.sizeGrows

end
