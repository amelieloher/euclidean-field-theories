module

public import KPZ.Statements.Sec09a.Concentration
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.JensenJoin
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec09a.Concentration
import KPZ.Proofs.Sec09a.Tails

/-!
# `KPZ.concentration`

The conditional proof `KPZ.concentration_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Concentration.Stmt`, without hypotheses. -/
theorem KPZ.concentration : KPZ.Concentration.Stmt :=
  KPZ.concentration_of
    KPZ.jensenJoin
    KPZ.deficit_bounds
    KPZ.normalScore_partB
    KPZ.exponentialTail_partB
    KPZ.concavityTails_partHeight
    KPZ.sampledPathTails

end
