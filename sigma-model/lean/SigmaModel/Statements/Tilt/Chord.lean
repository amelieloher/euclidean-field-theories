module

public import SigmaModel.Defs.Tilt.Gain
public import SigmaModel.Defs.Hist.Words
public import SigmaModel.Statements.Geom.ShortRotation

/-!
# l.tilt.chord, P2:L5589–5610
The deterministic chord comparison is on the actual test words. Noise moments
come from the actual product observation density before tests.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- Paired observations for any subsequent valid words. Their failure patches
are the union of patches of failed labels in both words. -/
def TiltChord.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
  ∀ d : Hist.StepData g.X g.Y g.Y g.TestLabel n,
    d.block = g.index → d.obsBlock = id →
    (∀ j, (d.rules j).Local) →
  ∀ (v v' : Config g.X n) (w w' u u' : Config g.Y n),
    (∀ y, 1/2 ≤ ‖g.mean φ v y‖ ∧ 1/2 ≤ ‖g.mean φ v' y‖ ∧
      (u y : Amb n) = hat (g.mean φ v y) ∧
      (u' y : Amb n) = hat (g.mean φ v' y)) →
    ∀ O : g.Y → Amb n →L[ℝ] Amb n,
      (∀ y z, ‖O y z‖ = ‖z‖) →
      (∀ y, O y (u y) = (u' y : Amb n)) →
      (∀ y, ‖O y - ContinuousLinearMap.id ℝ (Amb n)‖ = dist (u y) (u' y)) →
      (∀ y, O y (w y) = (w' y : Amb n)) →
    ∀ h h' : d.Word, h.Valid → h'.Valid →
    let F := h.1.failures ∪ h'.1.failures
    let Δ := fun y => dist ((runState (v,w) h.attempts).2 y)
      ((runState (v',w') h'.attempts).2 y)
    ∀ y, Δ y ≤ Real.sqrt (gain g φ v y * gain g φ v' y) *
      (∑ x, g.Q φ y x * dist (v x) (v' x)) +
      if y ∈ F.biUnion (fun j => (d.rules j).patch) then 2 else 0

/-- Actual observation noise moment (P2:L5594,L5598–5603). The large-strength
threshold depends on the flat part of the fixed cutoff and penalty. -/
def TiltChordNoise.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ t : Tests, t.Valid →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ g : Grid, g.Legal → ∀ B ≥ H₀, ∀ v : Config g.X n,
    (∀ y, 1/2 ≤ ‖g.mean φ v y‖) →
    let μ := g.noiseLaw φ t B v
    IsProbabilityMeasure μ ∧
    ∀ y, Integrable (fun w => g.noiseChord φ v w y ^ p) μ ∧
      (∫ w, g.noiseChord φ v w y ^ p ∂μ) ≤ C * B ^ (-p/2)

end SigmaModel
