module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Closed.LevelCap
import KPZ.Proofs.Closed.LevelDisplacement
import KPZ.Proofs.Sec09a.Room

/-!
# `KPZ.roomForAttempts`

The conditional proof `KPZ.roomForAttempts_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.RoomForAttempts.Stmt`, without hypotheses. -/
theorem KPZ.roomForAttempts : KPZ.RoomForAttempts.Stmt :=
  KPZ.roomForAttempts_of
    KPZ.levelCap
    KPZ.levelDisplacement

end
