module

public import YMFlow.M2.Proofs.FormalZ.Lim5
public import YMFlow.M2.Proofs.FormalZ.WLim

/-!
# x.formalz: the formal averages on `ℤ⁴` (12:116-127)

The proof of `YMFlow.M2.FormalZ.Stmt`. The helpers: `Alg` (`PartAlg`), `Maj`, `Norm1`-`Norm4`, `Lattice`, `Conv`,
`Conv2`, `Bound`, `Bound2` (majorants, anchored norms, `PartBound`), `Fin1`-`Fin3` (`PartConv`), `Lin1`, `Lin2`
(`PartLin`), `YMaj`, `YMaj2`, `Lim1`-`Lim5` (`PartLim`), `GIbp`, `GPoly`, `GHeat`, `GKern`, `GPartT` (the Gaussian
identity), `WPsd`, `WMom`, `WMu`, `WFin1`-`WFin4`, `WLim` (`PartWick`).
-/

public section

namespace YMFlow.M2.Proofs.FormalZ

/-- **x.formalz**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.HeatOps.Stmt N) →
    (_root_.YMFlow.M2.Vertices.Stmt N ε K) → (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) →
    (_root_.YMFlow.M2.NormEquiv.Stmt N) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.M2.ScalingAll.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    _root_.YMFlow.M2.FormalZ.Stmt N ε K := by
  intro N ε K _ hV hFS _ hKm _ hFl
  have hdeg := fun H q G => (hV.1 H q G).1
  exact ⟨partBound K hdeg hKm hFl hFS, partAlg K hdeg, partLin K hdeg hKm hFl hFS, partLim K hdeg hKm hFl hFS,
    partWick K hKm hFl, partConv K hdeg hKm hFl hFS⟩

end YMFlow.M2.Proofs.FormalZ
