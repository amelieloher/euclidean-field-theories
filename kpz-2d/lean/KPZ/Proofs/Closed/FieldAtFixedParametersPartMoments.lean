module

public import KPZ.Statements.Sec05.Field
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Sec05.Field

/-!
# `KPZ.fieldAtFixedParameters_partMoments`

The conditional proof `KPZ.fieldAtFixedParameters_partMoments_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.FieldAtFixedParameters.partMoments.Stmt`, without hypotheses. -/
theorem KPZ.fieldAtFixedParameters_partMoments : KPZ.FieldAtFixedParameters.partMoments.Stmt :=
  KPZ.fieldAtFixedParameters_partMoments_of
    KPZ.Foundations.stationaryMoments

end
