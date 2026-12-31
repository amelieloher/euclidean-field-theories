module

public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.BoxUpper
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Closed.VertexBound
import KPZ.Proofs.Sec09a.SampledInterval.PartI

/-!
# `KPZ.sampledInterval_partI`

The conditional proof `KPZ.sampledInterval_partI_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.SampledInterval.partI.Stmt`, without hypotheses. -/
theorem KPZ.sampledInterval_partI : KPZ.SampledInterval.partI.Stmt :=
  KPZ.sampledInterval_partI_of
    KPZ.deficit_bounds
    KPZ.vertexBound
    KPZ.boxUpper
    KPZ.cutsJoins_partBounds
    KPZ.roughBounds
    KPZ.sampledPathTails

end
