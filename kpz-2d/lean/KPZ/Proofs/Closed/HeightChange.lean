module

public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.FoundationsValueMoment
import KPZ.Proofs.Closed.MaximiserEnergy
import KPZ.Proofs.Sec05.HeightChange

/-!
# `KPZ.heightChange`

The conditional proof `KPZ.heightChange_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.HeightChange.Stmt`, without hypotheses. -/
theorem KPZ.heightChange : KPZ.HeightChange.Stmt :=
  KPZ.heightChange_of
    KPZ.maximiserEnergy
    KPZ.Foundations.valueMoment
    KPZ.Foundations.stationaryKernel
    KPZ.Foundations.stationaryInvariance

end
