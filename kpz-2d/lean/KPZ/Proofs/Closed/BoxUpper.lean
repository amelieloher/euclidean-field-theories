module

public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Sec09a.Box

/-!
# `KPZ.boxUpper`

The conditional proof `KPZ.boxUpper_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.BoxUpper.Stmt`, without hypotheses. -/
theorem KPZ.boxUpper : KPZ.BoxUpper.Stmt :=
  KPZ.boxUpper_of
    KPZ.deficit_bounds
    KPZ.cutsJoins_partBounds
    KPZ.concavityTails_partHeight

end
