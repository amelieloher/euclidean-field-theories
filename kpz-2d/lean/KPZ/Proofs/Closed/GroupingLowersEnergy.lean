module

public import KPZ.Statements.Sec09b.Drop
import KPZ.Proofs.Closed.AbruptTranslationDecorrelates
import KPZ.Proofs.Closed.IntervalEffectBound
import KPZ.Proofs.Closed.PartitionDisplacement
import KPZ.Proofs.Sec09b.Grouping

/-!
# `KPZ.groupingLowersEnergy`

The conditional proof `KPZ.groupingLowersEnergy_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.GroupingLowersEnergy.Stmt`, without hypotheses. -/
theorem KPZ.groupingLowersEnergy : KPZ.GroupingLowersEnergy.Stmt :=
  KPZ.groupingLowersEnergy_of
    KPZ.abruptTranslationDecorrelates
    KPZ.partitionDisplacement
    KPZ.intervalEffectBound

end
