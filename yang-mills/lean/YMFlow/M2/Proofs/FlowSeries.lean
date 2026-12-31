module

public import YMFlow.M2.Proofs.FlowSeries.Two
public import YMFlow.M2.Proofs.FlowSeries.Four

/-!
# Lemma 8.5 (l.flowseries)

Part (ii) is `FlowSeries/Two`, part (iii) `FlowSeries/Three2`, part (iv) `FlowSeries/Four`. The statements
`QuadForm` and `HeatOps` are not used (the Maxwell coefficient `0` of `W_{∞,h}` is proved directly, as a limit of
the moments of the rows; see the notes).
-/

public section

namespace YMFlow.M2.Proofs.FlowSeries

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.M2.GraphsBound.Stmt N ε K) → (_root_.YMFlow.M2.Output.Stmt N ε K) →
    (_root_.YMFlow.M2.QuadForm.Stmt N) → (_root_.YMFlow.M2.HeatOps.Stmt N) →
    (_root_.YMFlow.M2.Vertices.Stmt N ε K) → (_root_.YMFlow.M2.JetForm.Stmt N) →
    (_root_.YMFlow.DerivNorm.Stmt N) → _root_.YMFlow.M2.FlowSeries.Stmt N ε K :=
  fun _ _ _ hKm hG hO _ _ hV hJ hD _ _ Fd =>
    ⟨partII hKm hG hV hD Fd, partIII hKm hG hO hJ hD Fd, partIV hKm hG hO hJ hD Fd⟩

end YMFlow.M2.Proofs.FlowSeries
