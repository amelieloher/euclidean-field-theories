module

public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Closed.AfterNewMax
import KPZ.Proofs.Closed.LevelCap
import KPZ.Proofs.Closed.LongFlatRanges
import KPZ.Proofs.Closed.OneAttempt
import KPZ.Proofs.Closed.RoomForAttempts
import KPZ.Proofs.Sec09a.SizeGrows

/-!
# `KPZ.sizeGrows`

The conditional proof `KPZ.sizeGrows_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.SizeGrows.Stmt`, without hypotheses. -/
theorem KPZ.sizeGrows : KPZ.SizeGrows.Stmt :=
  KPZ.sizeGrows_of
    KPZ.roomForAttempts
    KPZ.oneAttempt
    KPZ.levelCap
    KPZ.longFlatRanges
    KPZ.afterNewMax

end
