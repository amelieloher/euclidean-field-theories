module

public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Sec08.SampledPath

/-!
# `KPZ.sampledPathTails`

The conditional proof `KPZ.sampledPathTails_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.SampledPathTails.Stmt`, without hypotheses. -/
theorem KPZ.sampledPathTails : KPZ.SampledPathTails.Stmt :=
  KPZ.sampledPathTails_of
    KPZ.concavityTails_partHeight

end
