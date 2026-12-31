module

public import SigmaModel.Statements.Moves.Matching
public import SigmaModel.Defs.Hist.Trial
public import SigmaModel.Defs.Hist.Symmetry
public import SigmaModel.Defs.Hist.Match

/-!
# x.hist.stepdata: the step data of the actual rules (P2:L1463–1506, L1809–1815)

The join of the rule families of p.cpt.moves and the histories of Section 5. These are
definitions only. They are here and not in `Defs` since they use the input of the
observation moves.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ContDiff

namespace SigmaModel

namespace Hist

noncomputable section

abbrev PathEquivs {X Y B J : Type} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}
    (rules : J → MoveRule X Y B block obs n) :=
  (j : J) → (rules j).Mark → ℝ → State X Y n ≃ State X Y n

/-- The step data of an observation, P2:L1809–1815. The energy is zero off the chart. The
noise cutoff is extended smoothly to small block means by the guard `cm` of P2:L1166, since
the noise chord is discontinuous where a mean vanishes. On the chart nothing is changed. -/
def observationData {n : ℕ} (a : ObservationMoveInput n) (φ : ℝ → ℝ) (t : Tests)
    (cm : PassProfile (1/4) (1/2)) (b : ℝ) (rules : a.Rules) (E : PathEquivs rules)
    (budget cap : ℕ) : StepData a.g.X a.g.Y a.g.Y a.g.TestLabel n where
  block := a.g.index
  obsBlock := id
  rules := rules
  b := b
  energy := by
    classical
    exact fun r => if r.1 ∈ chart t.τ then a.g.Aincoming φ t a.I.U r else 0
  chart := {r | r.1 ∈ chart t.τ}
  running := a.g.running φ t
  output := {r | Ecut t.rate r.2 < 8 * t.T ∧
    ∀ x, residualChord r.1 (a.S r.2) x ≤ 2 * t.σ}
  cutoff z r := match z with
    | .inl x => t.χ r.1 x
    | .inr Y => extendPass (cm.f (1 - ‖a.g.mean φ r.1 Y‖))
        (t.noiseCut.f (a.g.noiseChord φ r.1 r.2 Y))
  cutoffPatch z := match z with
    | .inl x => (ball x (t.rcut + 1)).image a.g.index
    | .inr Y => {Y}
  pathEquiv := E
  hasPaths := decide (4 ≤ n)
  budget := budget
  cap := cap

/-- The step data of the last stage, P2:L1463–1469. -/
def terminalData {R n : ℕ} [NeZero R] (t : Tests) (U : Config (Site R R) n → ℝ) (b : ℝ)
    (rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n) (E : PathEquivs rules)
    (budget cap : ℕ) : StepData (Site R R) Empty (Site R R) (Bond R) n where
  block := id
  obsBlock := noObs
  rules := rules
  b := b
  energy := by
    classical
    exact fun r => if r.1 ∈ chart t.τ then spinEnergy t U r.1 else 0
  chart := {r | r.1 ∈ chart t.τ}
  running := {r | r.1 ∈ endpointRunning t}
  output := {r | Ecut t.rate r.1 < t.T}
  cutoff z r := match z with | .inl x => t.χ r.1 x
  cutoffPatch z := match z with | .inl x => ball x (t.rcut + 1)
  pathEquiv := E
  hasPaths := decide (4 ≤ n)
  budget := budget
  cap := cap

/-- The step data of the first stage, P2:L1493–1506. -/
def initialData {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n)
    (E : PathEquivs rules) (budget cap : ℕ) :
    StepData (Site R R) Empty (Site R R) (InitialLabel R) n where
  block := id
  obsBlock := noObs
  rules := rules
  b := b
  energy r := torusEnergy b r.1 / b
  chart := Set.univ
  running := Set.univ
  output := {r | Ecut t.rate r.1 < 8 * t.T}
  cutoff _ _ := 1
  cutoffPatch z := match z with | .inl x => {x}
  pathEquiv := E
  hasPaths := true
  budget := budget
  cap := cap

/-- What the centres and the tests give on the residual support and on the chart:
CompactChartMeanMargin, CompactResidualMeans, CompactTestMargins (P2:L1156-1166, L1876). -/
def ObservationMargins {n : ℕ} (a : ObservationMoveInput n) (φ : ℝ → ℝ) (t : Tests) : Prop :=
  (∀ q : Config a.g.X n, q ∈ chart t.τ → ∀ Y, 3 / 4 < ‖a.g.mean φ q Y‖) ∧
  ∀ V ∈ chart t.τ, ∀ q : Config a.g.X n, (∀ x, residualChord q (a.S V) x ≤ 2 * t.σ) →
    q ∈ chart (t.τ / 4) ∧ (∀ Y, 1 / 2 < ‖a.g.mean φ q Y‖) ∧
    (Ecut t.rate V ≤ 8 * t.T →
      Ecut t.rate q < t.T / 2 ∧ ∀ Y, a.g.noiseChord φ q V Y < t.ν₀ / 2)

/-- The prescribed passes of a grid are literal (P2:L1130-1166). -/
def LiteralInput {n : ℕ} (a : ObservationMoveInput n) (φ : ℝ → ℝ) (t : Tests) (L j₀ M : ℕ)
    (C C₁ c₁ C₂ c₂ : ℝ) : Prop :=
  a.g.Legal ∧ a.g.L = L ∧ a.j₀ = j₀ ∧ a.M = M ∧
  a.A = Allocation.literal a.g t C (a.g.aCoeff C₁ c₁ C₂ c₂ t.τ M) (a.g.bCoeff φ C₂) ∧
  a.g.LocalCentres t.τ j₀ a.S

end

end Hist

end SigmaModel
