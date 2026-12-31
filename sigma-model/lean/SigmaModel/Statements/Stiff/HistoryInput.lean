module

public import SigmaModel.Defs.Stiff.Chain
public import SigmaModel.Defs.Hist.Trial

/-!
# u.clk.history-input, P2:L2440–2463, L2800–2817
Fine-energy bounds become block-energy bounds at rate one. At the last stage
the rate is measured in sites and is fixed before L.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Hist
open scoped ContDiff

namespace SigmaModel

/-- The incoming history hypotheses for the actual observation and for the
terminal change. The full chart allows arbitrary observations. Pure ninth
observation derivatives do not differentiate U. -/
def CompactHistoryInput.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ, IsBump φ →
  ∀ cK csp η B : ℝ, 0 < cK → 0 < csp → 0 < η → 0 < B →
  ∀ L : ℕ, 10 ≤ L → 8 ≤ L*min cK (min csp η) →
  ∀ t : Tests, t.Valid → ∀ M M' p, 0 < M' → 0 < p →
  ∀ s₀ : ℕ, L^2 ≤ s₀ →
    ∃ C : ℝ, ∃ P : ℕ, 0 < C ∧
    ∀ g : Grid, g.Legal → g.L = L → ∀ [LinearOrder g.TestLabel],
      ∀ (d : Hist.StepData g.X g.Y g.Y g.TestLabel n) (I : Compact.Incoming g n),
        1 ≤ d.b →
        (∀ q : Config g.X n, q ∈ chart t.τ → ∀ Y, 1/2 < ‖g.mean φ q Y‖) →
        d.block = g.index → d.obsBlock = id → d.chart = {r | r.1 ∈ chart t.τ} →
        (∀ r ∈ d.chart, d.energy r = g.Aincoming φ t I.U r) →
        StepRegular t.τ csp d.b M M' p I.U I.K →
        (∀ x y, |I.K x y| ≤ B * Real.exp (-2*csp*siteDist x y)) →
        IncrementMatch true t.τ 1 η s₀ I.U I.U →
        Hist.Incoming d C P 1 (4+2*((s₀+L-1)/L))

/-- The incoming history bounds of the last stage and of the stages appended at every level.
The threshold is s₀ itself: here blocks are sites, the matches are the identity, and each bond
penalty has range one, so it cancels for s ≥ 1 and is at most C|A| at s = 0. The chain keeps
the bounds for U and for the histories with the same margin s₀. P2:L2459–2463, L4573–4582. -/
def TerminalHistoryInput.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ cK csp η B : ℝ, 0 < cK → 0 < csp → 0 < η → 0 < B →
  ∀ t : Tests, t.Valid → ∀ M M' p, 0 < M' → 0 < p → ∀ s₀ : ℕ,
  ∃ C : ℝ, ∃ P : ℕ, 0 < C ∧
  ∀ R : ℕ, ∀ [NeZero R] [LinearOrder (Bond R)], 3 ≤ R →
  ∀ (d : Hist.StepData (Site R R) Empty (Site R R) (Bond R) n)
    (U : Config (Site R R) n → ℝ) K (a₂ : ℝ) (cut : PassProfile 1 2),
      1 ≤ d.b → Hist.TerminalStep d t U a₂ cut →
      StepRegular t.τ csp d.b M M' p U K →
      (∀ x y, |K x y| ≤ B*Real.exp (-2*csp*siteDist x y)) →
      IncrementMatch true t.τ 1 η s₀ U U →
      Hist.Incoming d C P (min 1 (min csp η)/2) s₀

/-- The incoming history bounds of the first stage, P2:L2450, L2462, L3606. The energy is
the nearest neighbour energy, so the constant depends on n only; the rate is in sites. -/
def InitialHistoryInput.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 < C ∧
  ∀ R : ℕ, ∀ [NeZero R] [LinearOrder (InitialLabel R)], 3 ≤ R →
  ∀ (d : Hist.StepData (Site R R) Empty (Site R R) (InitialLabel R) n) (t : Tests),
    1 ≤ d.b → Hist.InitialStep d t → Hist.Incoming d C 0 1 1

end SigmaModel
