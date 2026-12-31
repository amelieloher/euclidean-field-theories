module

public import SigmaModel.Statements.Bg.Lp.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# b.martingale-lq

`l.cost.angles` reverses the finite filtration and centres the bounded weighted
differences at L4995–L5016. The initial spin, the differences and their conditional
means have finite moments at the chosen real order `q ≥ 2`.
The coefficient of the sum is exactly `q - 1` and is independent of dimension,
length, law and the filtration. The quadratic bound from L4226 also applies here.
-/

@[expose] public section

open MeasureTheory Finset

namespace SigmaModel.Bg

/-- Squared `L^q` bound for a finite segment of a Hilbert-valued martingale. -/
def MartingaleLq.Stmt : Prop :=
  ∀ (Ω E : Type) [m : MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (S : ℕ → Ω → E) (N : ℕ) (q : ℝ),
    2 ≤ q → Martingale S ℱ μ → MemLp (S 0) (ENNReal.ofReal q) μ →
    (∀ i < N, MemLp (S (i + 1) - S i) (ENNReal.ofReal q) μ) →
    MemLp (S N) (ENNReal.ofReal q) μ ∧
      lpNorm (S N) (ENNReal.ofReal q) μ ^ 2 ≤ lpNorm (S 0) (ENNReal.ofReal q) μ ^ 2 +
        (q - 1) * ∑ i ∈ range N, lpNorm (S (i + 1) - S i) (ENNReal.ofReal q) μ ^ 2

/-- Only the pairing of each increment with the previous sum is used. -/
def OrthogonalLq.Stmt : Prop :=
  ∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (S : ℕ → Ω → E) (N : ℕ) (q : ℝ), 2 ≤ q →
    MemLp (S 0) (ENNReal.ofReal q) μ →
    (∀ i < N, MemLp (S (i + 1) - S i) (ENNReal.ofReal q) μ) →
    (∀ i < N, (∫ ω, ‖S i ω‖ ^ (q - 2) * inner ℝ (S i ω) (S (i + 1) ω - S i ω) ∂μ) = 0) →
    MemLp (S N) (ENNReal.ofReal q) μ ∧
      lpNorm (S N) (ENNReal.ofReal q) μ ^ 2 ≤ lpNorm (S 0) (ENNReal.ofReal q) μ ^ 2 +
        (q - 1) * ∑ i ∈ range N, lpNorm (S (i + 1) - S i) (ENNReal.ofReal q) μ ^ 2

end SigmaModel.Bg
