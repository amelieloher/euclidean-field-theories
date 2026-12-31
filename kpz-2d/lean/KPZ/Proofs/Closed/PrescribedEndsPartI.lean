module

public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Closed.SampledIntervalPartI
import KPZ.Proofs.Closed.SampledIntervalPartII
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec09a.PrescribedEnds

/-!
# `KPZ.prescribedEnds_partI`

The conditional proof `KPZ.prescribedEnds_partI_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.PrescribedEnds.partI.Stmt`, without hypotheses. -/
theorem KPZ.prescribedEnds_partI : KPZ.PrescribedEnds.partI.Stmt :=
  KPZ.prescribedEnds_partI_of
    KPZ.sampledInterval_partI
    KPZ.sampledInterval_partII
    KPZ.cutsJoins_partBounds
    KPZ.concavityTails_partHeight
    KPZ.sampledPathTails
    KPZ.roughBounds

end
