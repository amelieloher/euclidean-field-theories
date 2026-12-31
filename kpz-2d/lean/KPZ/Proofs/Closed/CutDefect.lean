module

public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Closed.VertexBound
import KPZ.Proofs.Sec09a.SampledInterval.CutDefect

/-!
# `KPZ.cutDefect`

The conditional proof `KPZ.cutDefect_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.CutDefect.Stmt`, without hypotheses. -/
theorem KPZ.cutDefect : KPZ.CutDefect.Stmt :=
  KPZ.cutDefect_of
    KPZ.vertexBound
    KPZ.cutsJoins_partBounds
    KPZ.roughBounds
    KPZ.sampledPathTails

end
