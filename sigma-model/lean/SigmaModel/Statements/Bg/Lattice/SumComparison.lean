module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# b.sum-comparison

`u.s67.phi` uses monotone integral comparison at L2652–L2656.
`l.drift.product/sums` at L2699–L2706 and `e.spin.sum` at L3544–L3548
use a decreasing power with index spacing bounded below. The endpoint weight
in `l.drift.product` at L2708–L2710 is the last weight in the sum.
Mathlib supplies `AntitoneOn.sum_le_integral`, `Finset.sum_range_by_parts`
and `Filter.Tendsto.cesaro`. The following are their quantitative applications.
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- Exact integral-comparison bound with arbitrary positive spacing and real exponent. -/
def PowerSumComparison.Stmt : Prop :=
  ∀ (q a d : ℝ), 1 < q → 0 < a → 0 < d →
    ∀ (N : ℕ) (b : ℕ → ℝ), (∀ i < N, a + d * i ≤ b i) →
      (∑ i ∈ Finset.range N, (b i) ^ (-q)) ≤ a ^ (-q) + a ^ (1 - q) / (d * (q - 1))

/-- The threshold may depend on the log exponent and the spacing. The constant depends on the log
exponent and the positive lower spacing bound. L2655–L2656 supply the lower spacing
from the strength grid, read from the smallest stiffness back towards the largest. -/
def LogSumComparison.Stmt : Prop :=
  ∀ (D : ℕ) (d : ℝ), 0 < d →
    ∃ A C : ℝ, 1 < A ∧ 0 < C ∧
      ∀ (a : ℝ), A ≤ a → ∀ (N : ℕ) (b : ℕ → ℝ), (∀ i < N, a + d * i ≤ b i) →
        (∑ i ∈ Finset.range N, Real.log (b i) ^ D / (b i) ^ 2) ≤ C * Real.log a ^ D / a

/-- Abel's inequality with the partial sum ending at the last included index. -/
def AbelBound.Stmt : Prop :=
  ∀ (N : ℕ) (D : ℝ) (u w : ℕ → ℝ), 0 ≤ D →
    (∀ n ≤ N + 1, |∑ i ∈ Finset.range n, u i| ≤ D) →
    |∑ i ∈ Finset.range (N + 1), u i * w i| ≤
      D * (|w N| + ∑ i ∈ Finset.range N, |w (i + 1) - w i|)

/-- A lower bound on the stiffness and the geometric error give the first
comparison at L2654. -/
def GeometricSumComparison.Stmt : Prop :=
  ∀ (ρ a : ℝ), 0 ≤ ρ → ρ < 1 → 0 < a →
    ∀ (N : ℕ) (b : ℕ → ℝ), (∀ i < N, a ≤ b i) →
      (∑ i ∈ Finset.range N, ρ ^ i / b i) ≤ a⁻¹ / (1 - ρ)

end SigmaModel.Bg
