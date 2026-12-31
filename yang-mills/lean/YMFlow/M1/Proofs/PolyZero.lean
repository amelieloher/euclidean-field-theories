module

public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Proofs.PolyZero.Poly
public import YMFlow.M1.Proofs.PolyZero.One

/-!
# Statement 6.14 (PolyZero), `YMFlow.PolyZero.Stmt`

Second claim: `1 - ⟨1⟩ = ∫(1-χ)`, bounded by the bad event (Statement 6.9(a), `Jensen`).
First claim: for the row functions `f^{ea} = ⟨X_a, ∇_e F⟩` of the interpolated field, the interpolation
identity of Statement 6.11 gives `⟨f⟩ - E f = Σ_{e,a} ⟨h^{ea}⟩ - E f · (⟨1⟩ - 1)` (`PolyZero.Ident*`);
near rows are bounded by the integration by parts of Statement 6.10 (`PolyZero.Rows`), far rows
pointwise by the decay of `F_e` of Statement 6.13 (`PolyZero.Quant`, `PolyZero.Total`), and the sums are
lattice sums (`PolyZero.Sums`, `PolyZero.Fine`); the three totals are `≤ α^{-1/2+ε₁}` for large `α`
(`PolyZero.Final`, `PolyZero.Poly`).
-/

public section

namespace YMFlow.M1.PolyZero

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.KForm.Stmt N ε K) →
    (_root_.YMFlow.CondLaw.Stmt N ε K) → (_root_.YMFlow.Jensen.Stmt N ε K) →
    (_root_.YMFlow.Byparts.Stmt N ε K) → (_root_.YMFlow.Interpolation.Stmt N ε K) →
    (_root_.YMFlow.Fe.Stmt N ε K) → _root_.YMFlow.PolyZero.Stmt N ε K :=
  fun _ _ _ hF hK hC hJ hB hI hFe => ⟨partPoly hF hK hC hJ hB hI hFe, partOne hC hJ⟩

end YMFlow.M1.PolyZero
