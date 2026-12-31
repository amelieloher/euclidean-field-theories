module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Closed.RemovalPartRatio
import KPZ.Proofs.Sec08.RemovalEvents

/-!
# `KPZ.removal_partEvents`

The conditional proof `KPZ.removal_partEvents_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Removal.partEvents.Stmt`, without hypotheses. -/
theorem KPZ.removal_partEvents : KPZ.Removal.partEvents.Stmt :=
  KPZ.removal_partEvents_of
    KPZ.removal_partRatio

end
