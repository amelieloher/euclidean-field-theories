module

public import KPZ.Statements.Sec06.Measurements
import KPZ.Proofs.Closed.SampledFunctionExpansion
import KPZ.Proofs.Closed.SmoothedCovarianceExpansion
import KPZ.Proofs.Sec06.Expansion
import KPZ.Proofs.Sec06.Measurements

/-!
# `KPZ.scalarMeasurementsExpansion`

The conditional proof `KPZ.scalarMeasurementsExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.ScalarMeasurementsExpansion.Stmt`, without hypotheses. -/
theorem KPZ.scalarMeasurementsExpansion : KPZ.ScalarMeasurementsExpansion.Stmt :=
  KPZ.scalarMeasurementsExpansion_of
    KPZ.smoothedCovarianceExpansion
    KPZ.observationExpansion
    KPZ.sampledFunctionExpansion

end
