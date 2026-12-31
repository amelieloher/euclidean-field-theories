module

public import KPZ.Statements.Sec09a.Deficit
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Sec09a.Deficit.JensenJoin

/-!
# `KPZ.jensenJoin`

The conditional proof `KPZ.jensenJoin_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.JensenJoin.Stmt`, without hypotheses. -/
theorem KPZ.jensenJoin : KPZ.JensenJoin.Stmt :=
  KPZ.jensenJoin_of
    KPZ.cutsJoins_partBounds

end
