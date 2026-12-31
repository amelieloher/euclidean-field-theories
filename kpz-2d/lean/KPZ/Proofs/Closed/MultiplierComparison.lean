module

public import KPZ.Statements.Sec05.Comparison
import KPZ.Proofs.Closed.ContactSquare
import KPZ.Proofs.Closed.MaximiserEnergy
import KPZ.Proofs.Closed.MeanVelocityPartIdentity
import KPZ.Proofs.Closed.StoppedEnergy
import KPZ.Proofs.Sec05.Comparison

/-!
# `KPZ.multiplierComparison`

The conditional proof `KPZ.multiplierComparison_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.MultiplierComparison.Stmt`, without hypotheses. -/
theorem KPZ.multiplierComparison : KPZ.MultiplierComparison.Stmt :=
  KPZ.multiplierComparison_of
    KPZ.contactSquare
    KPZ.stoppedEnergy
    KPZ.maximiserEnergy
    KPZ.meanVelocity_partIdentity

end
