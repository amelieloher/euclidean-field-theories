module

public import SigmaModel.Defs.Hist.Trial

/-!
# p.cpt.history/smooth (P2:L1815, L1878, L2481, L3011)
Continuity of the fixed-reference partition and regular integral in the
trial ratio, including every fixed spin derivative at fixed volume.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ContDiff

namespace SigmaModel

def HistoryTrialPartition.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (Q : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, ∀ f : TrialFactors d,
      (∀ θ ∈ trialRange, RuleProperties (d.trial f θ) C Q c₀ cPath ∧
        RuleSmooth (d.trial f θ) C Q) → TrialContinuous d f →
    ∀ E : Set d.Word, MeasurableSet E →
    ∀ r ∈ d.chart, ∀ m (I : Fin m → X ⊕ Y) v,
      ContinuousOn (fun θ => jointJet ((d.trial f θ).Z E) r I v) trialRange

def HistoryTrialRegular.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ t : Tests, t.Valid →
    ∀ (C : ℝ) (Q : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
    ∀ d : StepData g.X g.Y g.Y g.TestLabel n, ∀ f : TrialFactors d,
      (∀ θ ∈ trialRange, RuleProperties (d.trial f θ) C Q c₀ cPath ∧
        RuleSmooth (d.trial f θ) C Q) → TrialContinuous d f →
      d.chart = {r | r.1 ∈ chart t.τ} →
    ∀ (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (ρ ρ' : ℝ),
      0 < ρ → 0 < ρ' → ρ' < t.τ →
      ContDiffOn ℝ ∞ (normalizedExtension U) (ambientChart (chart t.τ)) →
      ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb n)))
        (ambientChart (chart ρ)) →
      (∀ V ∈ chart ρ, ∀ q, (∀ x, residualChord q (S V) x ≤ 2 * t.σ) →
        q ∈ chart ρ' ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖) →
    ∀ V ∈ chart ρ, ∀ m (I : Fin m → g.Y) v,
      ContinuousOn (fun θ =>
        jet (g.regularFactor φ t d.b U S ((d.trial f θ).Z ∅)) V I v) trialRange ∧
      ContinuousOn (fun θ => jet
        (fun V' => -Real.log (g.regularFactor φ t d.b U S ((d.trial f θ).Z ∅) V') /
          d.b) V I v) trialRange


/-- Conditional tests smooth near the restored input support, P2:L1815, L1878. -/
def HistoryTrialTests.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (Q : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, ∀ f : TrialFactors d,
      (∀ θ ∈ trialRange, RuleProperties (d.trial f θ) C Q c₀ cPath ∧
        RuleSmooth (d.trial f θ) C Q) → TrialContinuous d f →
    ∀ (F : Config X n → ℝ) (U : Set (Config X n)),
      Measurable F → IsOpen U → Prod.fst '' d.inputSupport ⊆ U →
      ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart U) →
    ∀ r ∈ d.output, ∀ m (I : Fin m → X ⊕ Y) v,
      ContinuousOn (fun θ => jointJet (fun r' =>
        ∫ γ, F (((d.trial f θ).weights ∅).undo r' γ) ∂(d.trial f θ).π ∅ r') r I v)
        trialRange

end SigmaModel

