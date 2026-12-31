module

public import KPZ.Statements.Sec05.Field
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Sec05.Field

/-!
# `KPZ.fieldAtFixedParameters_partLaw`

The conditional proof `KPZ.fieldAtFixedParameters_partLaw_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.FieldAtFixedParameters.partLaw.Stmt`, without hypotheses. -/
theorem KPZ.fieldAtFixedParameters_partLaw : KPZ.FieldAtFixedParameters.partLaw.Stmt :=
  KPZ.fieldAtFixedParameters_partLaw_of
    KPZ.Foundations.stationaryLaw
    KPZ.Foundations.stationaryInvariance

end
