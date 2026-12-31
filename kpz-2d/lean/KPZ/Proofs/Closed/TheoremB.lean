module

public import KPZ.Statements.Sec07.TheoremB
import KPZ.Proofs.Closed.WeakDirectionalMeasurements
import KPZ.Proofs.Sec07.Skew
import KPZ.Proofs.Sec07.TheoremB

/-!
# `KPZ.theoremB`

The conditional proof `KPZ.theoremB_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.TheoremB.Stmt`, without hypotheses. -/
theorem KPZ.theoremB : KPZ.TheoremB.Stmt :=
  KPZ.theoremB_of
    KPZ.directionalSkewLeadingCoefficient
    KPZ.weakDirectionalMeasurements

end
