module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Proofs.PertConv.Final

/-!
# x.pertconv (08:340-389, Steps 4-6 of the proof of p.perturbative)

Every sequence `G_{m,h,l} = D^lW_{m,h}(1)` of weight `≤ 2q+1` and every `a_{m,h}` converges exponentially.
The pairs are treated in the order of the weight, then of decreasing `l` (`Pair.lean`). For a pair of degree
`l ≥ 2` and weight `≥ 1`, `F_m = G_{m,h,l} - Ḡ_m` (`Ḡ_m = 0` for `l = 2`, the form of l.actions for `l ≥ 3`,
`Bar*.lean`) vanishes on gradients (x.gaugeobs) and satisfies `F_{m+1} = J_m^*F_m + F̃_m` (l.graphs (iii) and
(e.change), `Step.lean`), with `F̃_m` convergent (l.graphs (i)-(ii), `Graph*.lean`; the numbers `a_{m,i}`,
`Amh.lean`, through l.quadratic). The recursion converges by l.scaling (i)/(ii) and (iv) (`Solve`, `Rec*`),
the composition `J_{m}^*J_{i,j}^* = J_{i,j+1}^*` (`Comp.lean`) and the decay of `J_m` (l.fluctuation, l.km).
The limits are taken at the end (`GoodLim.lean`, `Final.lean`).
-/

public section

namespace YMFlow.M2.Proofs.PertConv

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.PertStep.Stmt N ε K) →
    (_root_.YMFlow.M2.GraphsChange.Stmt N ε K) → (_root_.YMFlow.M2.ScalingAll.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.Actions.Stmt N) →
    (_root_.YMFlow.M2.GaugeDiff.Stmt N) → (_root_.YMFlow.M2.GraphsBound.Stmt N ε K) →
    (_root_.YMFlow.M2.QuadForm.Stmt N) → (_root_.YMFlow.DerivNorm.Stmt N) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    _root_.YMFlow.M2.PertConv.Stmt N ε K := by
  intro N ε K hPS hGC hSA hKm hAc hGD hGB hQF hDN hFl hHaar q hq c Cj W a hL hR
  obtain ⟨H⟩ := hHaar.2.2.2
  exact (Setup.mk q hq c Cj W a hL hR hPS hGC hSA hKm hAc hGD hGB hQF hDN hFl H).final

end YMFlow.M2.Proofs.PertConv
