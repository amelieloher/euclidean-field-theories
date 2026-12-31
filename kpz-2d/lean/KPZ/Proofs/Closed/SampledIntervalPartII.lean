module

public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec09a.SampledInterval.PartII

/-!
# `KPZ.sampledInterval_partII`

The conditional proof `KPZ.sampledInterval_partII_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.SampledInterval.partII.Stmt`, without hypotheses. -/
theorem KPZ.sampledInterval_partII : KPZ.SampledInterval.partII.Stmt :=
  KPZ.sampledInterval_partII_of
    KPZ.sampledPathTails

end
