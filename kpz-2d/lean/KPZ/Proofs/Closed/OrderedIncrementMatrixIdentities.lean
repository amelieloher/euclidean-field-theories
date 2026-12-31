module

public import KPZ.Statements.Sec07.OrderedMatrix
import KPZ.Proofs.Foundations.MeasurementIntegrals.Prediction
import KPZ.Proofs.Sec07.Ordered

/-!
# `KPZ.orderedIncrementMatrixIdentities`

The conditional proof `KPZ.orderedIncrementMatrixIdentities_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.OrderedIncrementMatrixIdentities.Stmt`, without hypotheses. -/
theorem KPZ.orderedIncrementMatrixIdentities : KPZ.OrderedIncrementMatrixIdentities.Stmt :=
  KPZ.orderedIncrementMatrixIdentities_of
    KPZ.Foundations.conditionalPredictionLp

end
