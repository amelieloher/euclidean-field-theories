module

public import KPZ.Statements.Strong.Clauses.KernelsWindow
import KPZ.Proofs.Strong.Clauses.Kernels
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows

/-! # Paper 2, Lemma 8.2 (the rescaled kernels), for a window, without the growth hypothesis

The growth balances are produced from Theorem A (`uniformGrowthBounds_of_statements`, from
`sizeGrows` and `growthUpperBound`), and the clauses are `rescaledKernels`.
-/

namespace KPZ.Strong

/-- **Lemma 8.2 of paper 2**, for a window, with the growth balances produced. -/
public theorem rescaledKernelsWindow : RescaledKernelsWindow.Stmt := by
  intro η Cw hCw
  obtain ⟨δ, cStar, G, hG⟩ :=
    KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hCw
  exact ⟨δ, cStar, G, hG, rescaledKernels η Cw δ cStar G hCw hG⟩

end KPZ.Strong
