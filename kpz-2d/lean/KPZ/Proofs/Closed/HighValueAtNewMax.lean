module

public import KPZ.Statements.Sec09a.Concentration
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.ShortAttachment
import KPZ.Proofs.Sec09a.NewMax
import KPZ.Proofs.Sec09a.Tails

/-!
# `KPZ.highValueAtNewMax`

The conditional proof `KPZ.highValueAtNewMax_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.HighValueAtNewMax.Stmt`, without hypotheses. -/
theorem KPZ.highValueAtNewMax : KPZ.HighValueAtNewMax.Stmt :=
  KPZ.highValueAtNewMax_of
    KPZ.deficit_bounds
    KPZ.shortAttachment
    KPZ.exponentialTail_partA
    KPZ.normalScore_partA
    KPZ.concavityTails_partHeight

end
