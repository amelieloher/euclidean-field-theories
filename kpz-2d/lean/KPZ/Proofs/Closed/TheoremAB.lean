module

public import KPZ.Statements.MainTheorems
import KPZ.Proofs.Closed.StrongCouplingMeasurements
import KPZ.Proofs.Closed.WeakDirectionalMeasurements
import KPZ.Proofs.Closed.WeakRadiusMeasurements
import KPZ.Proofs.MainTheorems

/-!
# `KPZ.theoremAB_holds`

The conditional proof `KPZ.theoremAB_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.TheoremAB.Stmt`, without hypotheses. -/
theorem KPZ.theoremAB_holds : KPZ.TheoremAB.Stmt :=
  KPZ.theoremAB_of
    KPZ.weakRadiusMeasurements
    KPZ.strongCouplingMeasurements
    KPZ.weakDirectionalMeasurements

end
