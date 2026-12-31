module

public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Foundations.Flow.InterpolationMain
import KPZ.Proofs.Foundations.Flow.Value.Centres

/-!
# `KPZ.Foundations.valueDriftCentres`

The conditional proof `KPZ.Foundations.valueDriftCentres_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.ValueDriftCentres.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.valueDriftCentres : KPZ.Foundations.ValueDriftCentres.Stmt :=
  KPZ.Foundations.valueDriftCentres_of
    KPZ.Foundations.interpolation
    KPZ.Foundations.flowMass
    KPZ.Foundations.flowBasic

end
