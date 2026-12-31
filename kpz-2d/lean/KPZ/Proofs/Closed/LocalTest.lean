module

public import KPZ.Statements.Sec09a.Signal
import KPZ.Proofs.Closed.MomentsPartSemigroup
import KPZ.Proofs.Closed.RemovalPartEvents
import KPZ.Proofs.Closed.RemovalPartRatio
import KPZ.Proofs.Sec08.Association
import KPZ.Proofs.Sec09a.LocalTest

/-!
# `KPZ.localTest`

The conditional proof `KPZ.localTest_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.LocalTest.Stmt`, without hypotheses. -/
theorem KPZ.localTest : KPZ.LocalTest.Stmt :=
  KPZ.localTest_of
    KPZ.association_partCond
    KPZ.removal_partRatio
    KPZ.removal_partEvents
    KPZ.moments_partSemigroup

end
