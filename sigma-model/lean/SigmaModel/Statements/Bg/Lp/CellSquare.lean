module

public import SigmaModel.Statements.Bg.Lp.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# b.lp-cell-square

`l.lift.square/sum` uses this at L4224–L4231, with the mean field on a parent cell
as `v` and the difference of child and parent averages as `w`. Those averages give
the pointwise zero sum, and all arrays there are used at finite moment order.
The bound uses `p - 1` for every real `p ≥ 2`, uniformly in the cell cardinality.
-/

@[expose] public section

open MeasureTheory BigOperators

namespace SigmaModel.Bg.LpCellSquare

/-- First-order upper bound for the squared `L^p` norm used at L4226 and L5012.
The coefficient is `p - 1` even when the base field vanishes. -/
def QuadraticBound : Prop :=
  ∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (p : ℝ) (v w : Ω → E), 2 ≤ p →
    MemLp v (ENNReal.ofReal p) μ → MemLp w (ENNReal.ofReal p) μ →
    lpNorm (v + w) (ENNReal.ofReal p) μ ^ 2 ≤ lpNorm v (ENNReal.ofReal p) μ ^ 2 +
      2 * lpNorm v (ENNReal.ofReal p) μ ^ (2 - p) *
        (∫ ω, ‖v ω‖ ^ (p - 2) * inner ℝ (v ω) (w ω) ∂μ) +
      (p - 1) * lpNorm w (ENNReal.ofReal p) μ ^ 2

/-- Summing over a cell cancels the linear term. An empty cell gives two zero sums. -/
def CellBound : Prop :=
  ∀ (Ω ι E : Type) [MeasurableSpace Ω] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Ω) (p : ℝ) (v : Ω → E) (w : ι → Ω → E),
    2 ≤ p → MemLp v (ENNReal.ofReal p) μ →
    (∀ i, MemLp (w i) (ENNReal.ofReal p) μ) →
    (∀ᵐ ω ∂μ, ∑ i, w i ω = 0) →
    (∑ i, lpNorm (v + w i) (ENNReal.ofReal p) μ ^ 2) ≤
      (Fintype.card ι : ℝ) * lpNorm v (ENNReal.ofReal p) μ ^ 2 +
        (p - 1) * ∑ i, lpNorm (w i) (ENNReal.ofReal p) μ ^ 2

def Stmt : Prop := QuadraticBound ∧ CellBound

end SigmaModel.Bg.LpCellSquare
