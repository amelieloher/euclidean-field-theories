module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Closed.LevelCap
import KPZ.Proofs.Closed.ShortAttachment
import KPZ.Proofs.Sec09a.Attempt

/-!
# `KPZ.oneAttempt`

The conditional proof `KPZ.oneAttempt_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.OneAttempt.Stmt`, without hypotheses. -/
theorem KPZ.oneAttempt : KPZ.OneAttempt.Stmt :=
  KPZ.oneAttempt_of
    KPZ.shortAttachment
    KPZ.levelCap

end
