module

public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Sec09a.Box.Threefold

/-!
# `KPZ.threefoldMax`

The conditional proof `KPZ.threefoldMax_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.ThreefoldMax.Stmt`, without hypotheses. -/
theorem KPZ.threefoldMax : KPZ.ThreefoldMax.Stmt :=
  KPZ.threefoldMax_of
    KPZ.cutsJoins_partBounds
    KPZ.concavityTails_partHeight

end
