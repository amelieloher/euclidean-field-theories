module

public import SigmaModel.Statements.Excess.Sides

/-! l.count.bands (L7320–L7330), cyclic estimate L7330–L7340 and localized estimate L7342–L7343. -/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- Two cyclic intervals of rows, L7320–L7325 with proof L7329–L7340.
Inputs: `CountRect.Stmt`, `CountHS.Stmt`, closing-power replacement and
`Bg.TotalVariation.Stmt`. The full joint restriction and its two marginals are
measurable projections. Axis exchange handles either coordinate, and either interval
can consist of a single row. -/
def CountBandsCyclic.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ (R s : ℕ) [NeZero R], 3 ≤ R → 2 * s ≤ R →
      C * rBeta n β ≤ s → ∀ S T : Finset (Site R R), CountBandsSeparated s S T →
        countBandTV (n := n) β S T ≤
          ENNReal.ofReal (C * Real.sqrt ((R : ℝ) / s) * Real.exp (-(c * s / rBeta n β)))

/-- Localized two-band estimate, L7326–L7327 and L7342–L7343.
Inputs: `CountBandsCyclic.Stmt` and `CountSides.Stmt`. Transfer through a common
plane lift of the square, retaining the cyclic order and both gaps on side six times b. -/
def CountBandsLocal.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ (R s b : ℕ) [NeZero R], 3 ≤ R → 2 * s ≤ R →
      C * rBeta n β ≤ s → s ≤ b → 6 * b < R →
      ∀ (o : Site R R) (S T : Finset (Site R R)),
        S ∪ T ⊆ square o b → CountBandsSeparated s S T →
        countBandTV (n := n) β S T ≤
          ENNReal.ofReal (C * Real.sqrt ((6 * b : ℝ) / s) * Real.exp (-(c * s / rBeta n β)))

end SigmaModel
