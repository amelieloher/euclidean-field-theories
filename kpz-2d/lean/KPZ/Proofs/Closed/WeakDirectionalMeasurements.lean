module

public import KPZ.Statements.Sec07.Matrix
import KPZ.Proofs.Closed.MatrixEntriesExpansion
import KPZ.Proofs.Sec07.Measurements

/-!
# `KPZ.weakDirectionalMeasurements`

The conditional proof `KPZ.weakDirectionalMeasurements_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.WeakDirectionalMeasurements.Stmt`, without hypotheses. -/
theorem KPZ.weakDirectionalMeasurements : KPZ.WeakDirectionalMeasurements.Stmt :=
  KPZ.weakDirectionalMeasurements_of
    KPZ.matrixEntriesExpansion

end
