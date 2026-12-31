module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Closed.Concentration
import KPZ.Proofs.Sec09a.LevelCap.Cap

/-!
# `KPZ.levelCap`

The conditional proof `KPZ.levelCap_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.LevelCap.Stmt`, without hypotheses. -/
theorem KPZ.levelCap : KPZ.LevelCap.Stmt :=
  KPZ.levelCap_of
    KPZ.concentration

end
