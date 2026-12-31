module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# b.lyons-zheng

`e.field.reverse` (L8087–L8091) uses forward and reversed martingale increments.
On a mesh the stationary reversible Markov law supplies the orthogonality below
with `H = P_h G`. The past and reversed past supply the two tests. Compactness and
`L^∞` contraction supply the boundedness; the one-step estimate and Jensen bound
the moments of the centred increments. Summing coordinate estimates with
Minkowski in `L^m` gives a vector estimate with the trace of the carré du champ.

Related declarations:
`S1719.even_moment_sum` and `S1719.lyonsZheng_discrete`.
-/

@[expose] public section

open MeasureTheory Finset

namespace SigmaModel.Bg.LyonsZheng

/-- The moment coefficient depends only on the moment order and the displayed length. -/
def EvenMoment : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (a : ℕ → Ω → ℝ) (M y : ℝ) (N : ℕ), 1 ≤ m →
    (∀ k, Measurable (a k)) → (∀ k ω, |a k ω| ≤ M) →
    (∀ k < N, (∫ ω, (a k ω) ^ (2 * m) ∂P) ≤ y) →
    (∀ k < N, (∫ ω, (∑ i ∈ range k, a i ω) ^ (2 * m - 1) * a k ω ∂P) = 0) →
    (∫ ω, (∑ i ∈ range N, a i ω) ^ (2 * m) ∂P) ≤ (3 * 4 ^ m * N) ^ m * y

/-- The forward sum minus the reversed sum telescopes to the increment of `G + H`. -/
def Identity : Prop :=
  ∀ (E : Type) (x : ℕ → E) (G H : E → ℝ) (N : ℕ),
    (∑ i ∈ range N, (G (x (i + 1)) - H (x i))) -
      (∑ i ∈ range N, (G (x (N - (i + 1))) - H (x (N - i)))) =
        (G (x N) + H (x N)) - (G (x 0) + H (x 0))

/-- Moment bound on the increment in the discrete reversal identity.
The coefficient depends only on the order and the displayed length. -/
def ReversalBound : Prop :=
  ∀ (Ω E : Type) [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (X : ℕ → Ω → E)
    (G H : E → ℝ) (M y : ℝ) (N : ℕ), 1 ≤ m →
    (∀ k, Measurable (X k)) → Measurable G → Measurable H →
    (∀ x, |G x| ≤ M) → (∀ x, |H x| ≤ M) →
    let a := fun k ω => G (X (k + 1) ω) - H (X k ω)
    let b := fun k ω => G (X (N - (k + 1)) ω) - H (X (N - k) ω)
    (∀ k < N, (∫ ω, (a k ω) ^ (2 * m) ∂P) ≤ y) →
    (∀ k < N, (∫ ω, (b k ω) ^ (2 * m) ∂P) ≤ y) →
    (∀ k < N, (∫ ω, (∑ i ∈ range k, a i ω) ^ (2 * m - 1) * a k ω ∂P) = 0) →
    (∀ k < N, (∫ ω, (∑ i ∈ range k, b i ω) ^ (2 * m - 1) * b k ω ∂P) = 0) →
    (∫ ω, ((G (X N ω) + H (X N ω)) - (G (X 0 ω) + H (X 0 ω))) ^ (2 * m) ∂P) ≤
      4 ^ m * ((3 * 4 ^ m * N) ^ m * y)

def Stmt : Prop := EvenMoment ∧ Identity ∧ ReversalBound

end SigmaModel.Bg.LyonsZheng
