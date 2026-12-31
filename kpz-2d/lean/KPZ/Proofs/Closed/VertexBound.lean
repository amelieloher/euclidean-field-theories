module

public import KPZ.Statements.Sec09a.Deficit
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Sec09a.Deficit.VertexBound

/-!
# `KPZ.vertexBound`

The conditional proof `KPZ.vertexBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.VertexBound.Stmt`, without hypotheses. -/
theorem KPZ.vertexBound : KPZ.VertexBound.Stmt :=
  KPZ.vertexBound_of
    KPZ.concavityTails_partHeight

end
