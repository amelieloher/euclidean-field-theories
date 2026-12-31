module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Statements.Main

/-!
# t.cost.trace/i–ii and e.cost.higher

Paper L4763–L4787 and L5094–L5142. All smaller legal periods enter through
`FormCalc.IsCostPast`. The combined trace estimate uses the measurable majorant in
`TraceBound`. The input for conditional cost measurability is `Bg.FibreMeasurable.Stmt`.
The stiffness threshold follows H; the conclusion has no observation margin at j.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The before-interpolation estimate at any lower moment `m`, L5107–L5134.
The auxiliary moments, accuracies and margin can be chosen after `p,m` and before `B₀`.
The path estimates, subdivision and two-radius comparison are inputs. -/
def CostTraceLowMoment.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ H : ℝ, H₀ ≤ H → ∀ p p₀ m : ℝ, 2 ≤ p → 1 ≤ p₀ → 1 < m → m < p →
    ∃ C B₀ : ℝ, 0 ≤ C ∧ 1 ≤ B₀ ∧
      ∀ β : ℝ, H ≤ β → ∀ (j : ℕ), j ≤ gridTop n L H β →
        ∀ B : ℕ → ℝ, (∀ k ≤ j, IsRemaining n β ((L : ℝ) ^ k) (B k)) → B₀ ≤ B j →
        FormCalc.IsCostPast n L β p₀ p B j →
        ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ j ∣ R → ∀ a : Site R R,
          TraceBound (n := n) β (B j) a (L ^ j)
            ((L : ℝ) ^ j * B j ^ (-p₀)) m (C * B j ^ (-(1 / 3 : ℝ)))

/-- The higher moment through the current level (L4768–L4787).
The power is chosen from n and p before p₀, all auxiliary orders and the margin.
Inputs are `LocTileMoment.Stmt`, subdivision, conditional Jensen and interpolation. -/
def CostHigherMoment.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, 2 ≤ p → ∃ P : ℝ, 0 < P ∧
    ∀ L : ℕ, 2 ≤ L → IsDyadic L → ∀ H p₀ : ℝ, 1 ≤ H → 1 ≤ p₀ →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ β : ℝ, H ≤ β → ∀ (j : ℕ), j ≤ gridTop n L H β →
        ∀ B : ℕ → ℝ, (∀ k ≤ j, IsRemaining n β ((L : ℝ) ^ k) (B k)) → B₀ ≤ B j →
        FormCalc.IsCostPast n L β p₀ p B j →
        ∀ k ≤ j, ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ k ∣ R → ∀ a : Site R R,
          eLpNorm (FormCalc.traceRatio (n := n) β ((L : ℝ) ^ k * B k ^ (-p₀)) a (L ^ k))
            (⌈4 * p⌉₊ : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (B k ^ P * (B k / β))

/-- Factor two at all levels through j, L5102–L5140. Interpolation uses
`CostHigherMoment.Stmt` and `CostTraceLowMoment.Stmt`.
The same predicate includes the current level by advancing its endpoint to j+1. -/
def CostTraceFactorTwo.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ H : ℝ, H₀ ≤ H → ∀ p p₀ : ℝ, 2 ≤ p → 1 ≤ p₀ →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ β : ℝ, H ≤ β → ∀ (j : ℕ), j ≤ gridTop n L H β →
        ∀ B : ℕ → ℝ, (∀ k ≤ j, IsRemaining n β ((L : ℝ) ^ k) (B k)) → B₀ ≤ B j →
        FormCalc.IsCostPast n L β p₀ p B (j + 1)

/-- Trace bound, L5094–L5099 and L5142. The second pass uses
`CostTraceFactorTwo.Stmt` at 2p and `CostTraceLowMoment.Stmt` at (2p,p). -/
def CostTraceRate.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ H : ℝ, H₀ ≤ H → ∀ p p₀ : ℝ, 2 ≤ p → 1 ≤ p₀ →
    ∃ C B₀ : ℝ, 0 ≤ C ∧ 1 ≤ B₀ ∧
      ∀ β : ℝ, H ≤ β → ∀ j ≤ gridTop n L H β, ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
        B₀ ≤ B → ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ j ∣ R → ∀ a : Site R R,
          TraceBound (n := n) β B a (L ^ j)
            ((L : ℝ) ^ j * B ^ (-p₀)) p (C * B ^ (-(1 / 3 : ℝ)))

end SigmaModel
