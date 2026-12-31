module

public import KPZ.Statements.Sec06.Futures
import KPZ.Proofs.Closed.OneInterval
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Foundations.TorusMeasures.WeightedKernel
import KPZ.Proofs.Foundations.WeakCoordinate.ChangeUnits
import KPZ.Proofs.Foundations.WeakCoordinate.TrialProduct
import KPZ.Proofs.Sec06.Futures

/-!
# `KPZ.observationFuturesExpansion`

The conditional proof `KPZ.observationFuturesExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.ObservationFuturesExpansion.Stmt`, without hypotheses. -/
theorem KPZ.observationFuturesExpansion : KPZ.ObservationFuturesExpansion.Stmt :=
  KPZ.observationFuturesExpansion_of
    KPZ.oneInterval
    KPZ.Foundations.trialStrengthProductTaylor
    KPZ.Foundations.referenceCouplingChangeUnits
    KPZ.Foundations.weightedPositionKernelIntegral
    KPZ.Foundations.freePositionTransfer

end
