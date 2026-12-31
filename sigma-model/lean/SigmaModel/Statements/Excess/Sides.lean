module

public import SigmaModel.Statements.Excess.Rectangle
public import SigmaModel.Statements.Excess.Replacement
public import SigmaModel.Statements.Reflection.Limits

/-! u.s16.sides (L7295–L7308), the local-limit portion of Theorem A (L308–L317). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The comparable-side bound, L7295–L7305. Inputs: `CountOneSide.Stmt`,
`CountRect.Stmt`, exchange of the two axes and `Bg.TotalVariation.Stmt`.
The floor in the retained length is handled for R at least twelve. -/
def CountSidesStep.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β → ∀ D : CountFamily n,
    ∀ (R U : ℕ) [NeZero R] [NeZero U], 12 ≤ R → R ≤ U → U ≤ 2 * R →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    (∀ (t w : ℕ), R ≤ 2 * t → t ≤ 4 * R → R ≤ w → w ≤ 2 * R →
      Real.log (1 + D.s β t w) ≤ δ) →
    ∀ (o : Site 0 0) (s : ℕ), 3 * s ≤ R →
      Bg.tv (countRectMarginal (n := n) (t := R) (w := R) β (square o s))
        (countRectMarginal (n := n) (t := U) (w := U) β (square o s)) ≤
        ENNReal.ofReal (16 * Real.sqrt δ)

/-- Passing from comparable sides to the plane, L7307. Inputs:
`DyadicPlaneCompact.Stmt`, `Bg.CompactLaws.Stmt`, and `Bg.TotalVariationReal.Stmt`.
Dyadic comparisons have a summable error; all finite tests can be embedded into a square.
The TV limit agrees with the weak limit on each finite set of spins. -/
def CountSidesLimit.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β C c : ℝ), 0 < β → 0 < C → 0 < c →
    (∀ (R U : ℕ) [NeZero R] [NeZero U], 12 ≤ R → C * rBeta n β ≤ R →
      R ≤ U → U ≤ 2 * R → ∀ (o : Site 0 0) (s : ℕ), 3 * s ≤ R →
      Bg.tv (countRectMarginal (n := n) (t := R) (w := R) β (square o s))
        (countRectMarginal (n := n) (t := U) (w := U) β (square o s)) ≤
        ENNReal.ofReal (C * Real.exp (-(c * R / rBeta n β)))) →
    ∃ μ : ProbabilityMeasure (Config (Site 0 0) n), IsPlaneLimit β μ.1 ∧
      ∀ (R : ℕ) [NeZero R], 12 ≤ R → C * rBeta n β ≤ R →
      ∀ (o : Site 0 0) (s : ℕ), 3 * s ≤ R →
        SquareTVLe β R μ.1 o s
          (C / (1 - Real.exp (-(c * C))) * Real.exp (-(c * R / rBeta n β)))

/-- All integer sides and the local rate, L7295–L7308.
Inputs: `CountSidesStep.Stmt`, `CountSidesLimit.Stmt` and `CountRect.Stmt`.
The plane law is a probability measure and the finite projections in `SquareTVLe`
are measurable. -/
def CountSides.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β →
    ∃ μ : ProbabilityMeasure (Config (Site 0 0) n), IsPlaneLimit β μ.1 ∧
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → C * rBeta n β ≤ R →
        ∀ (o : Site 0 0) (s : ℕ), 3 * s ≤ R →
          SquareTVLe β R μ.1 o s (C * Real.exp (-(c * R / rBeta n β)))

end SigmaModel
