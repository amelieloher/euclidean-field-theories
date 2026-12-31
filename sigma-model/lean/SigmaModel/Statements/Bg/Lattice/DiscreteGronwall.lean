module

public import Mathlib.Analysis.ODE.DiscreteGronwall
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# b.discrete-gronwall

Used by `p.lift.product/gradient` at L4260–L4267 and L4283–L4289, `e.pin.square`
at L4661–L4666, and `u.s1011.pin-growth` at L4679–L4682. The coefficient is the
nonnegative reciprocal stiffness times the indicated squared weight. The endpoint
is included in the tail maximum, and the coefficient sum omits it. Mathlib's
`discrete_gronwall_Ico` gives the corresponding forward one-step estimate.
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- The exponential estimate also bounds the maximum over any later index. -/
def DiscreteGronwall.Stmt : Prop :=
  ∀ (N : ℕ) (a : ℝ) (c x : ℕ → ℝ), 0 ≤ a →
    (∀ j < N, 0 ≤ c j) →
    (∀ i ≤ N, x i ≤ a + ∑ j ∈ Finset.Ico i N, c j * x (j + 1)) →
    ∀ i k : ℕ, i ≤ k → k ≤ N →
      x k ≤ a * Real.exp (∑ j ∈ Finset.Ico i N, c j)

/-- Constant-multiplier backward iteration. L4648 and L4653–L4664 supply a
nonnegative contraction factor after the stated stiffness rescaling. -/
def BackwardsAffine.Stmt : Prop :=
  ∀ (N : ℕ) (q : ℝ) (b x : ℕ → ℝ), 0 ≤ q →
    (∀ i < N, x i ≤ q * x (i + 1) + b i) →
    ∀ i ≤ N, x i ≤ q ^ (N - i) * x N + ∑ j ∈ Finset.Ico i N, q ^ (j - i) * b j

end SigmaModel.Bg
