module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsFutureLaw
import KPZ.Proofs.Foundations.Flow.Pullback

/-!
# `KPZ.Foundations.stationaryLaw`

The conditional proof `KPZ.Foundations.stationaryLaw_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.StationaryLaw.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.stationaryLaw : KPZ.Foundations.StationaryLaw.Stmt :=
  KPZ.Foundations.stationaryLaw_of
    KPZ.Foundations.flowBasic
    KPZ.Foundations.flowSmoothing
    KPZ.Foundations.flowLaw

end
