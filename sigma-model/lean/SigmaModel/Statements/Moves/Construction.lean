module

public import SigmaModel.Statements.Moves.Rules

/-!
# p.cpt.moves, p.cpt.descent, l.cpt.count (P2:L1509–1536, L1708–1769)

The regular-stage construction for n≥4. The same family supplies the
probabilities, chart-preserving drops, path bounds and supported-word counts.
-/

@[expose] public section

open SigmaModel.Compact
namespace SigmaModel

noncomputable section

/-- The selecting chord is within a bounded distance of the original test.
These are the conclusions of the failure-trigger and pass-extension lemmas. -/
def Compact.Grid.SelectingPasses {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests)
    (P : PassData g.X g.Y g.Y g.TestLabel n) (k : ℕ) : Prop :=
  ∀ r ∈ g.running φ d, ∀ j, P.pass j r < 1 →
    (∃ e : Bond g.fine, g.index e.1 ∈ ball (P.centre j) k ∧
      2 * d.δ ≤ chord r.1 e) ∨
    (∃ Y ∈ ball (P.centre j) k, 2 * d.δ ≤ g.noiseChord φ r.1 r.2 Y)

end
end SigmaModel
