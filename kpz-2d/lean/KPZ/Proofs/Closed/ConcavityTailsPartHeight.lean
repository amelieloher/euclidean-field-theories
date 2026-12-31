module

public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.TailsHeight
import KPZ.Proofs.Sec08.TailsMax

/-!
# `KPZ.concavityTails_partHeight`

The conditional proof `KPZ.concavityTails_partHeight_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.ConcavityTails.partHeight.Stmt`, without hypotheses. -/
theorem KPZ.concavityTails_partHeight : KPZ.ConcavityTails.partHeight.Stmt :=
  KPZ.concavityTails_partHeight_of
    KPZ.concavityTails_partMax

end
