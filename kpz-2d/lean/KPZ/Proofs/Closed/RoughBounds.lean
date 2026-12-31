module

public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.RemovalPartRatio
import KPZ.Proofs.Sec08.Rough

/-!
# `KPZ.roughBounds`

The conditional proof `KPZ.roughBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.RoughBounds.Stmt`, without hypotheses. -/
theorem KPZ.roughBounds : KPZ.RoughBounds.Stmt :=
  KPZ.roughBounds_of
    KPZ.removal_partRatio
    KPZ.concavityTails_partHeight

end
