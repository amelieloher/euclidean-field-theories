module

public import SigmaModel.Defs.Stiff.Order
public import SigmaModel.Statements.Moves.Matching

/-!
# u.clk.history-input: the marked families of one step, P2:L1463–1536, L2440–2463, L2800–2817

The families of p.cpt.moves on the actual and on the reference grid, the literal step data for all
trial ratios, and their properties. All constants are fixed before the strength.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel.Stiff

noncomputable section

/-- Constants of the literal allocation and of the extended passes. P2:L1130–1166, L1510. -/
structure PassConstants (τ : ℝ) where
  cτ : PassProfile (τ/4) (τ/2)
  cm : PassProfile (1/4) (1/2)
  grow : ℝ
  C₁ : ℝ
  c₁ : ℝ
  C₂ : ℝ
  c₂ : ℝ
  M : ℕ
  k₀ : ℕ
  Cpass : ℝ

def PassConstants.Positive {τ : ℝ} (P : PassConstants τ) : Prop :=
  0 < P.grow ∧ 0 < P.C₁ ∧ 0 < P.c₁ ∧ 0 < P.C₂ ∧ 0 < P.c₂ ∧ 1 ≤ P.Cpass

/-- Constants of the conclusions of p.cpt.moves. At n = 3 there are no paths and cpath is not
used. -/
structure MoveConstants where
  B : ℝ
  c₀ : ℝ
  cpath : ℝ
  cnoise : ℝ
  k : ℕ
  N : ℕ

def MoveConstants.Positive (K : MoveConstants) : Prop :=
  1 ≤ K.B ∧ 0 < K.c₀ ∧ 0 < K.cpath ∧ 0 < K.cnoise ∧ 0 < K.k

variable {d : ℕ} (r : ClockRules d)

/-- The input of the moves with the literal allocation. P2:L1130–1143. -/
def ClockRules.input (P : PassConstants r.t.τ) (g : Grid) (I : Incoming g (d+1))
    (S : Config g.Y (d+1) → Config g.X (d+1)) : ObservationMoveInput (d+1) where
  g := g
  I := I
  A := Allocation.literal g r.t P.grow (g.aCoeff P.C₁ P.c₁ P.C₂ P.c₂ r.t.τ P.M)
    (g.bCoeff r.φ P.C₂)
  S := S
  j₀ := r.j
  M := P.M

/-- The passes of one grid: allocation, margins, supports, extension and selection.
P2:L1130–1166, L1471–1512. -/
structure ClockRules.PassInput (P : PassConstants r.t.τ) (b : ℝ)
    (a : ObservationMoveInput (d+1)) : Prop where
  bounds : a.A.Bounds
  margins : ObservationMargins a r.φ r.t
  passes : ∀ θ ∈ trialRange, let Q := a.g.movePassData r.φ r.t P.cτ P.cm b θ a.A a.S a.j₀ a.M
    (∀ j, Q.patch j ⊆ ball (Q.centre j) P.k₀) ∧
      LocalPassExtension a.g.index id Q b P.Cpass P.k₀ ∧ a.g.SelectingPasses r.φ r.t Q P.k₀

/-- The passes on every pair of grids at every level. -/
def ClockRules.Passes (P : PassConstants r.t.τ) : Prop :=
  ∃ b₀ N₀ : ℝ, 1 ≤ b₀ ∧ ∀ g g' : Grid, r.Pair g g' → N₀ ≤ g.coarse → ∀ b ≥ b₀,
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
    r.PassInput P b (r.input P g I S) ∧ r.PassInput P b (r.input P g' I' S')

/-- The rule families of a pair of grids for all trial ratios. P2:L1509–1536, L1769. -/
structure ClockRules.RulePair (P : PassConstants r.t.τ) (K : MoveConstants) (b : ℝ) (D : ℕ)
    (a a' : ObservationMoveInput (d+1)) (base : a.Rules) (ratios : ∀ j, (base j).RatioFamily)
    (base' : a'.Rules) (ratios' : ∀ j, (base' j).RatioFamily) : Prop where
  range : (D : ℝ) ≤ K.B * (1 + Real.log b) + 1
  reference : a'.ReferenceRules r.φ r.t P.cτ P.cm b K.B K.c₀ K.cpath K.cnoise K.k D K.N
    (decide (4 ≤ d+1)) base' ratios'
  actual : a.ActualRules a' r.φ r.t P.cτ P.cm b K.B K.c₀ K.cpath K.cnoise K.k D K.N
    (decide (4 ≤ d+1)) base' ratios' base ratios

/-- p.cpt.moves on every pair of grids at every level. -/
def ClockRules.Families (P : PassConstants r.t.τ) (K : MoveConstants) : Prop :=
  ∃ (b₀ B₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧ ∀ g g' : Grid, r.Pair g g' → ∀ b ≥ b₀,
    B₀*(1+Real.log b)^m ≤ g.coarse →
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
  ∃ D base ratios base' ratios',
    r.RulePair P K b D (r.input P g I S) (r.input P g' I' S') base ratios base' ratios'

/-- One rule family with one choice of the path equivalences, the budget and the cap for all
trial ratios. P2:L1815, L1878, L3011. -/
structure TrialSystem {n : ℕ} (a : ObservationMoveInput n) where
  order : LinearOrder a.g.TestLabel
  base : a.Rules
  ratios : ∀ j, (base j).RatioFamily
  equiv : PathEquivs base
  budget : ℕ
  cap : ℕ

/-- The literal step data of the base family. -/
def TrialSystem.baseData {n : ℕ} {a : ObservationMoveInput n} (T : TrialSystem a) (φ : ℝ → ℝ)
    (t : Tests) (cm : PassProfile (1/4) (1/2)) (b : ℝ) :
    StepData a.g.X a.g.Y a.g.Y a.g.TestLabel n :=
  observationData a φ t cm b T.base T.equiv T.budget T.cap

/-- The stage at the trial ratio θ. -/
def TrialSystem.stage {a : ObservationMoveInput (d+1)} (T : TrialSystem a) (φ : ℝ → ℝ)
    (t : Tests) (cm : PassProfile (1/4) (1/2)) (b θ : ℝ) : StageData a.g d where
  order := T.order
  data := (T.baseData φ t cm b).trial T.ratios θ
  centres := a.S
  allocation := a.A

/-- Properties of one system at all trial ratios. The incoming history bounds are kept at the
absolute block rate 1, since the history rate must not depend on csp and η.
P2:L1968–1980, L2440–2463. -/
structure ClockRules.System (cm : PassProfile (1/4) (1/2)) (b : ℝ)
    (a : ObservationMoveInput (d+1)) (T : TrialSystem a) : Prop where
  continuous : TrialContinuous (T.baseData r.φ r.t cm b) T.ratios
  stage : ∀ θ ∈ trialRange, r.Stage b θ a.I (T.stage r.φ r.t cm b θ)
  incoming : ∀ θ ∈ trialRange, letI := T.order
    Hist.Incoming (T.stage r.φ r.t cm b θ).data r.Cmove r.Pmove 1 r.s₀

/-- The matched energies e.hist.mixed between two grids, at the constants of the moves and at the
block rate 1. The history estimates use one constant for the rules and for the energies.
P2:L1976–1980, L2452–2457. -/
def ClockRules.Energetic (cm : PassProfile (1/4) (1/2)) (b : ℝ) (same : Bool)
    {a a' : ObservationMoveInput (d+1)} (T : TrialSystem a) (T' : TrialSystem a') : Prop :=
  ∀ (A : Finset a.g.Y) (A' : Finset a'.g.Y) (l : ℕ), ∀ m : Match A A' l, m.sameGrid = same →
  ∀ p : RulePatchMap a.g.index id a'.g.index id m, p.GridOffsets →
    MatchedEnergy (T.baseData r.φ r.t cm b) (T'.baseData r.φ r.t cm b) p r.Cmove r.Pmove 1 r.s₀

/-- The systems of a pair of grids. The rule families are kept, since the matches and the
symmetries of the step data are read from them. -/
structure ClockRules.SystemPair (P : PassConstants r.t.τ) (K : MoveConstants) (b : ℝ)
    (a a' : ObservationMoveInput (d+1)) (T : TrialSystem a) (T' : TrialSystem a') : Prop where
  rules : ∃ D, r.RulePair P K b D a a' T.base T.ratios T'.base T'.ratios
  actual : r.System P.cm b a T
  reference : r.System P.cm b a' T'
  energies : r.Energetic P.cm b true T T ∧ r.Energetic P.cm b true T' T' ∧
    r.Energetic P.cm b false T T'
  translations : ∀ θ ∈ trialRange, (T'.stage r.φ r.t P.cm b θ).Translations

/-- p.cpt.history input on every pair of grids at every level. -/
def ClockRules.Systems (P : PassConstants r.t.τ) (K : MoveConstants) : Prop :=
  ∃ (b₀ B₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧ ∀ g g' : Grid, r.Pair g g' → ∀ b ≥ b₀,
    B₀*(1+Real.log b)^m ≤ g.coarse →
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
  ∃ T T', r.SystemPair P K b (r.input P g I S) (r.input P g' I' S') T T'

/-! ### The first stage -/

/-- Two marked stages of tori match: the energies at all patches, with the constants of the moves
and the rate 1, and the rules beyond a fixed margin l₀. P2:L1769, L1976–1980. -/
def ClockRules.FirstMatch (l₀ : ℕ) (same : Bool) {R R' : ℕ} [NeZero R] [NeZero R']
    (N : MarkedStage (Site R R) Empty (Site R R) (InitialLabel R) (d+1))
    (N' : MarkedStage (Site R' R') Empty (Site R' R') (InitialLabel R') (d+1)) : Prop :=
  letI := N.order
  letI := N'.order
  ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (l : ℕ), A.Nonempty →
    ∀ m : Match A A' l, m.sameGrid = same →
    ∀ p : RulePatchMap N.data.block N.data.obsBlock N'.data.block N'.data.obsBlock m,
      MatchedEnergy N.data N'.data p r.Cmove r.Pmove 1 r.s₀ ∧
      (l₀ ≤ l → Nonempty (MatchedRules N.data N'.data p))

/-- Marked data of the first stage on two tori: rule properties, incoming bounds at the rate 1,
all symmetries of the reference torus, and the matches. -/
structure ClockRules.FirstPair (β : ℝ) (l₀ : ℕ) {R R' : ℕ} [NeZero R] [NeZero R']
    (N : MarkedStage (Site R R) Empty (Site R R) (InitialLabel R) (d+1))
    (N' : MarkedStage (Site R' R') Empty (Site R' R') (InitialLabel R') (d+1)) : Prop where
  actual : r.First β N
  reference : r.First β N'
  incoming : letI := N.order
    letI := N'.order
    Hist.Incoming N.data r.Cmove r.Pmove 1 r.s₀ ∧ Hist.Incoming N'.data r.Cmove r.Pmove 1 r.s₀
  symmetric : letI := N'.order
    ∀ σ : Site R' R' ≃ Site R' R', TorusSymmetry σ →
      ∃ S : StepSymmetry N'.data, S.Valid N'.data ∧ S.block = σ ∧ S.fine = σ
  matched : r.FirstMatch l₀ true N N ∧ r.FirstMatch l₀ true N' N' ∧ r.FirstMatch l₀ false N N'

/-- p.cpt.moves and p.cpt.history for the first stage. The patches have a fixed radius, so the
sides need only a fixed lower bound. P2:L1493–1506. -/
def ClockRules.Firsts : Prop :=
  ∃ (b₀ : ℝ) (N₀ l₀ : ℕ), 1 ≤ b₀ ∧ ∀ β ≥ b₀, ∀ (R R' : ℕ) [NeZero R] [NeZero R'],
    N₀ ≤ R → N₀ ≤ R' → ∃ N N', r.FirstPair β l₀ (R := R) (R' := R') N N'

/-! ### The last stage -/

/-- The terminal rules of two tori, with their matches and symmetries. P2:L1463–1469. -/
structure ClockRules.EndRules (K : MoveConstants) (b : ℝ) (D : ℕ) {R R' : ℕ} [NeZero R]
    [NeZero R'] (U : Config (Site R R) (d+1) → ℝ) (U' : Config (Site R' R') (d+1) → ℝ)
    (rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs (d+1))
    (rules' : Bond R' → MoveRule (Site R' R') Empty (Site R' R') id noObs (d+1)) : Prop where
  range : (D : ℝ) ≤ K.B * (1 + Real.log b) + 1
  actual : TerminalRuleGood r.t U r.cut r.a₂ b K.B K.c₀ K.cpath K.k D K.N
    (decide (4 ≤ d+1)) rules
  reference : TerminalRuleGood r.t U' r.cut r.a₂ b K.B K.c₀ K.cpath K.k D K.N
    (decide (4 ≤ d+1)) rules'
  matched : EndpointMatches (terminalPassData r.t r.a₂ r.cut) (terminalPassData r.t r.a₂ r.cut)
    D (decide (4 ≤ d+1)) false rules rules'
  symmetric : EndpointSymmetric (terminalPassData r.t r.a₂ r.cut) (decide (4 ≤ d+1)) rules'

/-- The terminal moves on every pair of tori at every level. The bounds of l.clk.pred are given
for grids; a torus of large side is the fine side of a legal grid with block side L. -/
def ClockRules.EndFamilies (K : MoveConstants) : Prop :=
  ∃ (b₀ B₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧
  ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 4*R ≤ R' → r.t.mesh ∣ R' →
  ∀ b ≥ b₀, B₀*(1+Real.log b)^m ≤ R →
  ∀ (k : ℕ) (U : Config (Site R R) (d+1) → ℝ) (Q : Matrix (Site R R) (Site R R) ℝ)
    (U' : Config (Site R' R') (d+1) → ℝ) (Q' : Matrix (Site R' R') (Site R' R') ℝ)
    (κ : Lattice → ℝ), r.Level k b U Q U' Q' κ →
  ∃ D rules rules', r.EndRules K b D U U' rules rules'

/-- The jets of the trajectory of Paper 1 at level zero are those of the nearest neighbour
energy, since the formal polynomials vanish there. P2:L2980, L2993. -/
def ZeroLevel {d : ℕ} (T : DriftSeries d Lattice) : Prop :=
  ∀ t : ℝ, (∀ y, (T.eval t).K 0 y = laplaceForm y) ∧
  ∀ R : ℕ, ∀ [NeZero R], 3 ≤ R → let S := (T.eval t).fold (Periods.square R R)
    S.F = poleJet (m := 4) (d := d) (fun q : Config (Site R R) (d+1) => torusEnergy 1 q) ∧
    S.G = poleJet (m := 6) (d := d) (fun q : Config (Site R R) (d+1) => torusEnergy 1 q)

end
end SigmaModel.Stiff
