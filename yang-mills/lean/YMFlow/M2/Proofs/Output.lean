module

public import YMFlow.M2.Proofs.Output.SymZ
public import YMFlow.M2.Proofs.Output.Transfer

/-!
# l.output (Lemma 8.4): invariance of the output

`PartSeries` (`Output/Series`): the torus coefficients `P^Λ_j` are a block average (l.laplace (i)), their
derivatives at `0` converge to `seriesForms` (l.graphs (iv), M1 Fluctuation (vi), x.heatgauss), and the
expansion is unique; the sums converge absolutely by l.graphs (i) with the inputs of (e.derivnorm).
`PartI`: translations (`Output/Trans`, exact on the torus), point symmetries (`Output/SymZ`, through
l.laplace (ii) on the region `{U : U^σ ∈ 𝒱_r}`), conjugation by constants (`Output/Conj`) and `G'_{h,1} = 0`.
`PartII` (`Output/Transfer`): gauge invariance on tori (Step 3, `Output/GInvT`), passed to `ℤ⁴` (Step 4), and
`G'_{h,2}` vanishes on gradients by x.gaugeobs.
-/

public section

namespace YMFlow.M2.Proofs.Output

/-- **Lemma l.output.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Laplace.Stmt N ε K) → (_root_.YMFlow.M2.GraphsTorus.Stmt N ε K) →
    (_root_.YMFlow.M2.GaugeDiff.Stmt N) → (_root_.YMFlow.M2.HeatOps.Stmt N) →
    (_root_.YMFlow.M2.HeatGauss.Stmt N ε K) → (_root_.YMFlow.M2.GraphsBound.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.DerivNorm.Stmt N) →
    _root_.YMFlow.M2.Output.Stmt N ε K := by
  intro N ε K hL hGT hGD _ hHG hGB hF hDN
  have hy : Hyps N ε K := ⟨hL, hHG, hGT, hF, hDN⟩
  exact ⟨partSeries K hL hGT hHG hGB hF hDN, partI hy, partII hy hGD⟩

end YMFlow.M2.Proofs.Output
