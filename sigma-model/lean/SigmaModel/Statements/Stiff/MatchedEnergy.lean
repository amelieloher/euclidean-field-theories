module

public import SigmaModel.Statements.Hist.Data
public import SigmaModel.Defs.Stiff.Comparison

/-!
# u.clk.history-input, matched energies, P2:L1976–1980, L2452–2457

The input e.hist.mixed of the matched histories for the step data of two grids. Only U is not
local; the other terms of the energies cancel between matched changes.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Hist

namespace SigmaModel

/-- Observation stages. Eight times the block rate is kept in L, so the rate is one in blocks,
and the margin s ≥ 4+2 s₀/L leaves the fine margin ⌊L(s-2)/2⌋ ≥ s₀. The condition on the fine
sides is needed: with equal numbers of blocks and different fine sides there is no fine match,
and the hypothesis on U would be empty. P2:L1976–1980, L2452–2457. -/
def ObservationMatchedEnergy.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ η : ℝ, 0 < η → ∀ L : ℕ, 10 ≤ L → 8 ≤ L * η →
  ∀ t : Tests, t.Valid → ∀ s₀ : ℕ, L ^ 2 ≤ s₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ (a a' : ObservationMoveInput n), a.g.Legal → a'.g.Legal →
    a.g.L = L → a'.g.L = L → ∀ same : Bool, (same = true → a.g.fine = a'.g.fine) →
    (same = false → a.g.fine ≤ a'.g.fine ∧ a'.g.remainder = 0) →
    IncrementMatch same t.τ 1 η s₀ a.I.U a'.I.U →
  ∀ (cm : PassProfile (1 / 4) (1 / 2)) (b : ℝ), 1 ≤ b →
  ∀ (rules : a.Rules) (rules' : a'.Rules) (E : PathEquivs rules) (E' : PathEquivs rules')
    (budget cap budget' cap' : ℕ),
  ∀ (A : Finset a.g.Y) (A' : Finset a'.g.Y) (l : ℕ), ∀ m : Match A A' l, m.sameGrid = same →
  ∀ p : RulePatchMap a.g.index id a'.g.index id m, p.GridOffsets →
    MatchedEnergy (observationData a φ t cm b rules E budget cap)
      (observationData a' φ t cm b rules' E' budget' cap') p C 0 1 (4 + 2 * ((s₀ + L - 1) / L))

/-- The terminal stages, where blocks are sites and the rate is η; the energy of the first
stage is local and needs no input. P2:L1976–1980, L2459–2463. -/
def TerminalMatchedEnergy.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ η : ℝ, 0 < η → ∀ s₀ : ℕ, ∀ t : Tests, t.Valid → ∀ same : Bool,
  ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 3 ≤ R' →
  ∀ (U : Config (Site R R) n → ℝ) (U' : Config (Site R' R') n → ℝ),
    IncrementMatch same t.τ 1 η s₀ U U' → ∀ b : ℝ, 1 ≤ b →
  ∀ (rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n)
    (rules' : Bond R' → MoveRule (Site R' R') Empty (Site R' R') id noObs n)
    (E : PathEquivs rules) (E' : PathEquivs rules') (budget cap budget' cap' : ℕ),
  ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (l : ℕ),
  ∀ m : Match A A' l, m.sameGrid = same →
  ∀ p : RulePatchMap (id : Site R R → Site R R) noObs (id : Site R' R' → Site R' R') noObs m,
    MatchedEnergy (terminalData t U b rules E budget cap)
      (terminalData t U' b rules' E' budget' cap') p 1 0 η (4 + s₀)

end SigmaModel
