module

public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Closed.RemovalPartRatio
import KPZ.Proofs.Sec08.CutBounds

/-!
# `KPZ.cutsJoins_partBounds`

The conditional proof `KPZ.cutsJoins_partBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.CutsJoins.partBounds.Stmt`, without hypotheses. -/
theorem KPZ.cutsJoins_partBounds : KPZ.CutsJoins.partBounds.Stmt :=
  KPZ.cutsJoins_partBounds_of
    KPZ.removal_partRatio

end
