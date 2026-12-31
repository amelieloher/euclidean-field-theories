module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Closed.PrescribedEndsPartII
import KPZ.Proofs.Sec09a.LevelCap.Displacement

/-!
# `KPZ.levelDisplacement`

The conditional proof `KPZ.levelDisplacement_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.LevelDisplacement.Stmt`, without hypotheses. -/
theorem KPZ.levelDisplacement : KPZ.LevelDisplacement.Stmt :=
  KPZ.levelDisplacement_of
    KPZ.prescribedEnds_partII

end
