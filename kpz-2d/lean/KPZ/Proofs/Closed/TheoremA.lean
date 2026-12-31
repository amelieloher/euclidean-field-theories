module

public import KPZ.Statements.MainTheorems
import KPZ.Proofs.Closed.StrongCouplingMeasurements
import KPZ.Proofs.Closed.WeakRadiusMeasurements
import KPZ.Proofs.MainTheorems

/-!
# `KPZ.theoremA_holds`

The conditional proof `KPZ.theoremA_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.TheoremA.Stmt`, without hypotheses. -/
theorem KPZ.theoremA_holds : KPZ.TheoremA.Stmt :=
  KPZ.theoremA_of
    KPZ.weakRadiusMeasurements
    KPZ.strongCouplingMeasurements

end
