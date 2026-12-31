module

public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Foundations.Flow.Future.Joint

/-!
# `KPZ.Foundations.flowLaw_partJointNoise`

The conditional proof `KPZ.Foundations.flowLaw_partJointNoise_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowLaw.partJointNoise.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowLaw_partJointNoise : KPZ.Foundations.FlowLaw.partJointNoise.Stmt :=
  KPZ.Foundations.flowLaw_partJointNoise_of

end
