module

public import SigmaModel.Statements.Hist.Data

/-!
# p.cpt.history: the reference step data are symmetric (P2:L1864, L2993)

Witnesses of `Hist.StepSymmetry`, also for wrapped translations.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ContDiff

namespace SigmaModel

/-- P2:L1864, L2993: witnesses of StepSymmetry, for wrapped translations also. -/
def HistoryObservationSymmetry.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ t : Tests, t.Valid →
  ∀ (cτ : PassProfile (t.τ / 4) (t.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)) (L j₀ M : ℕ),
    10 ≤ L → ∀ C C₁ c₁ C₂ c₂ : ℝ, 0 < C → 0 < C₁ → 0 < c₁ → 0 < C₂ → 0 < c₂ →
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (k D : ℕ) (b θ B : ℝ), 1 ≤ b → 1 / 2 ≤ θ → θ ≤ 2 → 1 ≤ B →
  ∀ a : ObservationMoveInput n, LiteralInput a φ t L j₀ M C C₁ c₁ C₂ c₂ →
    CutoffGuards (R := a.g.coarse) (n := n) t →
    K ≤ a.g.coarse → a.g.remainder = 0 → a.g.ReferenceCentres t.τ a.S →
    ReferenceSymmetry t.τ a.I.U →
  ∀ rules : a.Rules,
    RuleFamily (a.g.movePassData φ t cτ cm b θ a.A a.S a.j₀ a.M) (a.g.running φ t)
      b B k D rules →
    a.Symmetric φ t cτ cm b θ (decide (4 ≤ n)) rules →
  ∀ (E : PathEquivs rules) (budget cap : ℕ) (σ : a.g.Y ≃ a.g.Y) (f : a.g.X ≃ a.g.X),
    a.g.Symmetry σ f →
    let d := observationData a φ t cm b rules E budget cap
    ∃ S : StepSymmetry d, S.Valid d ∧ S.block = σ ∧ S.observation = σ ∧ S.fine = f

/-- The first stage has all symmetries of the torus. -/
def HistoryInitialSymmetry.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid → ∀ (k D : ℕ) (b B : ℝ), 1 ≤ b → 1 ≤ B →
  ∀ (R : ℕ) [NeZero R], 3 ≤ R →
  ∀ rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n,
    RuleFamily (initialPassData t b) Set.univ b B k D rules →
    EndpointSymmetric (initialPassData t b) true rules →
  ∀ (E : PathEquivs rules) (budget cap : ℕ) (σ : Site R R ≃ Site R R), TorusSymmetry σ →
    let d := initialData t b rules E budget cap
    ∃ S : StepSymmetry d, S.Valid d ∧ S.block = σ ∧ S.fine = σ

/-- The last stage on the reference torus: translations by whole terminal intervals, the
first clause of Stiff.Chain.TerminalMatched. -/
def HistoryTerminalSymmetry.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid → ∀ (cut : PassProfile 1 2) (a₂ : ℝ), 8 < a₂ →
  ∀ (k D : ℕ) (b B : ℝ), 1 ≤ b → 1 ≤ B → ∀ (R : ℕ) [NeZero R], 3 ≤ R → t.mesh ∣ R →
  ∀ U : Config (Site R R) n → ℝ, ReferenceSymmetry t.τ U →
  ∀ rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n,
    RuleFamily (terminalPassData t a₂ cut) {r | r.1 ∈ endpointRunning t} b B k D rules →
    EndpointSymmetric (terminalPassData t a₂ cut) (decide (4 ≤ n)) rules →
  ∀ (E : PathEquivs rules) (budget cap : ℕ) (v : Site R R),
    v.1.val % t.mesh = 0 → v.2.val % t.mesh = 0 →
    let d := terminalData t U b rules E budget cap
    ∃ S : StepSymmetry d, S.Valid d ∧ ∀ x, S.fine x = x + v

end SigmaModel
