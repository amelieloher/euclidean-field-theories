module

public import KPZ.Statements.Sec09b.Drop
import KPZ.Proofs.Closed.GroupingLowersEnergy
import KPZ.Proofs.Closed.IntervalEffectBound
import KPZ.Proofs.Sec09b.Upper

/-!
# `KPZ.growthUpperBound`

The conditional proof `KPZ.growthUpperBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.GrowthUpperBound.Stmt`, without hypotheses. -/
theorem KPZ.growthUpperBound : KPZ.GrowthUpperBound.Stmt :=
  KPZ.growthUpperBound_of
    KPZ.intervalEffectBound
    KPZ.groupingLowersEnergy

end
