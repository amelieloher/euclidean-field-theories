module

public import KPZ.Statements.Sec07.Matrix
import KPZ.Proofs.Sec06.Expansion
import KPZ.Proofs.Sec07.Entries

/-!
# `KPZ.matrixEntriesExpansion`

The conditional proof `KPZ.matrixEntriesExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.MatrixEntriesExpansion.Stmt`, without hypotheses. -/
theorem KPZ.matrixEntriesExpansion : KPZ.MatrixEntriesExpansion.Stmt :=
  KPZ.matrixEntriesExpansion_of
    KPZ.observationExpansion

end
