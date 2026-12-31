module

public import KPZ.Statements.Sec09a.Deficit
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec09a.Deficit

/-!
# `KPZ.deficit_bounds`

The conditional proof `KPZ.deficit_bounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Deficit.Stmt`, without hypotheses. -/
theorem KPZ.deficit_bounds : KPZ.Deficit.Stmt :=
  KPZ.deficit_bounds_of
    KPZ.cutsJoins_partBounds
    KPZ.roughBounds
    KPZ.concavityTails_partHeight
    KPZ.sampledPathTails

end
