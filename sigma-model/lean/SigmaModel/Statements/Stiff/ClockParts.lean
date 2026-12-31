module

public import SigmaModel.Defs.Stiff.Systems
public import SigmaModel.Statements.Stiff.Reference

/-!
# The parts of `CompactClockConstruction`: facts on energies, and the three kinds of stages
P2:L1463–1536, L1968–1980, L2440–2463, L2800–2817, L2890–2901, L2993, L4573–4582.

No part contains a chain. `ForLocalTests` gives the order of the constants where smallness of the
tests is used; the other parts hold for every fixed choice of the rules.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel

noncomputable section

/-! ### Facts on one energy -/

/-- The scalar Hessian of a smooth rotation invariant energy is symmetric with zero sums. The
gradient at a constant field vanishes, since the rotations which fix a unit vector have no other
fixed vector; its derivative along the rotations gives the zero sums. P2:L2602–2604. -/
def ScalarHessianMatrix.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (R : ℕ) [NeZero R] (τ rate b : ℝ) (M : ℕ → ℝ) (M' p : ℝ)
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ), 0 < τ →
    StepRegular τ rate b M M' p U K → K.transpose = K ∧ ∀ x, ∑ y, K x y = 0

/-- From the bounds of e.clk.reg to the class of energies of Section 4. The constant precedes
the chart, the strength and the side. The quadratic part contributes at orders one and two, and
the summation of K uses its decay. P2:L2355–2362. -/
def StepRegularEnergy.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (M : ℕ → ℝ) (M' B csp : ℝ), (∀ m, 0 < M m) → 0 < M' → 0 < B → 0 < csp →
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ (R : ℕ) [NeZero R] (τ b p : ℝ) (U : Config (Site R R) n → ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ), 0 < τ → τ ≤ 1 →
    StepRegular τ csp b M M' p U K → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
    (∀ x y, |K x y| ≤ B * Real.exp (-2*csp*siteDist x y)) →
    IsRegularEnergy τ C csp U

/-! ### Tests -/

/-- Facts on the tests alone. Sources: `CompactTruncation`, `CompactTruncationChoice` (the bound
is monotone in the radius and in the chord), `CompactReservedBonds`, `CompactTerminalMargins`.
P2:L980–988, L1465–1469, L1895–1914. -/
def ClockLocalTests.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ForLocalTests d φ fun r => r.LocalTests

/-! ### Observation stages -/

/-- The passes on both grids at every level: `CompactChordTransfer`, `CompactAllocationCoefficients`,
`CompactTestMargins`, `CompactResidualMeans`, `CompactChartMeanMargin`, `CompactPassExtension`,
`CompactPassJets`, `CompactFailureTrigger`. P2:L1100–1166, L1471–1512. -/
def ClockPasses.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ForLocalTests d φ fun r => r.LocalTests → r.Predictions →
    ∃ P : PassConstants r.t.τ, P.Positive ∧ r.Passes P

/-- The rule families from given passes: `CompactObservationMatchedMoves` for n ≥ 4 and
`CompactObservationReplacementMoves` for n = 3, where the plane kernel gives the invariant
comparison matrix. At n = 3 the patch radius is fixed, and b₀ makes it smaller than
K.B (1 + log b). P2:L1508–1536, L1651–1684, L1769. -/
def ClockFamilies.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ForLocalTests d φ fun r => r.LocalTests → r.Predictions →
    ∀ P : PassConstants r.t.τ, P.Positive → r.Passes P →
      ∃ K : MoveConstants, K.Positive ∧ r.Families P K

/-- The step data of the families: `HistoryObservationData`, raised to the common constants by
`RuleRaise`, `CompactHistoryInput` for the incoming bounds at the block rate 1 and the threshold
4+2⌈s₀/L⌉ ≤ s₀, `ObservationMatchedEnergy` with its constant below the common one, and
`HistoryObservationSymmetry` for the translations. P2:L1760–1815, L1968–1980, L2440–2463. -/
def ClockSystems.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ClockRules d, r.Sizes → r.LocalTests → r.Predictions →
  ∀ (P : PassConstants r.t.τ) (K : MoveConstants), P.Positive → K.Positive →
    r.Passes P → r.Families P K → ForMoves fun radius C Q cDrop cPath =>
      (r.withMoves radius C Q cDrop cPath).Systems P K

/-- The conditional data of the systems. `ChainConditional` at the history rate α = 1 gives the
input; `HistoryTrialRegular` the continuity in the ratio (θ times the output is -b⁻¹ log of the
regular factor); `HistoryObservationSymmetry` the symmetries of the output on the reference grid.
The history rate vh depends on d and φ only, so it precedes the rates csp, η and α. P2:L2440–2463,
L2481, L2993, L3009–3014. -/
def ClockConditional.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∃ v₀ : ℝ, 0 < v₀ ∧
  ∀ r : ClockRules d, r.φ = φ → r.Sizes → r.LocalTests → r.Predictions →
    1 ≤ r.Cmove → 0 < r.cDrop → 0 < r.cPath →
  ∀ (P : PassConstants r.t.τ) (K : MoveConstants), P.Positive → K.Positive →
  ∃ C₀ c₀ b₀ N₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ b₀ ∧
  ∀ Ch ch vh : ℝ, C₀ ≤ Ch → 0 < ch → ch ≤ c₀ → 0 < vh → vh ≤ v₀ →
  ∀ g g' : Grid, r.Pair g g' → N₀ ≤ g.coarse → ∀ b ≥ b₀,
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
  ∀ (T : TrialSystem (r.input P g I S)) (T' : TrialSystem (r.input P g' I' S')),
    r.SystemPair P K b (r.input P g I S) (r.input P g' I' S') T T' →
  ∃ (W : ℝ → ConditionalData g d) (W' : ℝ → ConditionalData g' d),
    r.Trial b I Ch ch vh (T.stage r.φ r.t P.cm b) W ∧
    r.Trial b I' Ch ch vh (T'.stage r.φ r.t P.cm b) W' ∧
    ∀ θ ∈ trialRange, ReferenceSymmetry r.t.τ ((W' θ).output θ)

/-- The increments of the histories of the systems. `HistoryObservationMatch` gives the matched
rules beyond a logarithmic margin and `HistoryRetainedMatch` the retained histories beyond another
one. `HistoryWideIncrement` at the rate α = 1, with its margin above both, gives the bound at all
margins. The empty set is trivial.
P2:L2148–2154, L2452–2457, L2800–2817. -/
def ClockHistories.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∃ v₀ : ℝ, 0 < v₀ ∧
  ∀ r : ClockRules d, r.φ = φ → r.Sizes → r.LocalTests →
    1 ≤ r.Cmove → 0 < r.cDrop → 0 < r.cPath →
  ∀ (P : PassConstants r.t.τ) (K : MoveConstants), P.Positive → K.Positive →
  ∃ C₀ c₀ b₀ N₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ b₀ ∧
  ∀ Ch ch vh : ℝ, C₀ ≤ Ch → 0 < ch → ch ≤ c₀ → 0 < vh → vh ≤ v₀ →
  ∀ g g' : Grid, r.Pair g g' → N₀ ≤ g.coarse → ∀ b ≥ b₀,
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
  ∀ (T : TrialSystem (r.input P g I S)) (T' : TrialSystem (r.input P g' I' S')),
    r.SystemPair P K b (r.input P g I S) (r.input P g' I' S') T T' →
  ∀ θ ∈ trialRange, ∀ (W : ConditionalData g d) (W' : ConditionalData g' d),
    W.tests = r.t → W'.tests = r.t → W.b = b → W'.b = b →
    W.Z = (T.stage r.φ r.t P.cm b θ).Z → W'.Z = (T'.stage r.φ r.t P.cm b θ).Z →
    HistoryIncrement W W true Ch ch vh ∧ HistoryIncrement W' W' true Ch ch vh ∧
      HistoryIncrement W W' false Ch ch vh

/-! ### The first stage -/

/-- The marked data of the first stage: `CompactInitialMatchedMoves`, `HistoryInitialData`,
`RuleRaise`, `InitialHistoryInput`, `HistoryInitialSymmetry`, `HistoryInitialMatch`. The energy is
the nearest neighbour energy, so the matched energies hold with the constant of a bond: beyond the
margin 1 all changed bonds are matched. P2:L1493–1506, L1976–1980, L2450, L3606. -/
def ClockFirsts.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ForLocalTests d φ fun r => r.LocalTests →
    ForMoves fun radius C P cDrop cPath => (r.withMoves radius C P cDrop cPath).Firsts

/-- The histories of the first stage: `HistoryLogDecay`, `HistoryLogAgreement`,
`HistoryNormalisation`, `HistoryPartitionSmooth`, `HistoryRotation`, the symmetries, and
`HistoryRetainedMatch`, `HistoryWideIncrement` at the rate α = 1. The rate v depends on d only.
P2:L2440–2463, L2817, L2895, L2993. -/
def ClockFirstHistory.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ v : ℝ, 0 < v ∧
  ∀ r : ClockRules d, r.Sizes → r.LocalTests → 1 ≤ r.Cmove → 0 < r.cDrop → 0 < r.cPath →
  ∀ l₀ : ℕ, ∃ C c b₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ b₀ ∧
  ∀ β ≥ b₀, ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 3 ≤ R' → ∀ N N',
    r.FirstPair β l₀ (R := R) (R' := R') N N' →
    InitialHistoryBound r.t.τ β C c v (endZ N) ∧ InitialHistoryBound r.t.τ β C c v (endZ N') ∧
    ReferenceSymmetry r.t.τ (endZ N') ∧
    IncrementMatch true r.t.τ (C*Real.exp (-c*β)) v 0
      (fun q => Real.log (endZ N q)) (fun q => Real.log (endZ N q)) ∧
    IncrementMatch true r.t.τ (C*Real.exp (-c*β)) v 0
      (fun q => Real.log (endZ N' q)) (fun q => Real.log (endZ N' q)) ∧
    IncrementMatch false r.t.τ (C*Real.exp (-c*β)) v 0
      (fun q => Real.log (endZ N q)) (fun q => Real.log (endZ N' q))

/-- Level zero from the bounds on the histories: `CompactInitialGrid` and the vanishing of the
formal polynomials at level zero. The jets have the constant 1 there, below all r.e m.
P2:L2890–2901, L2993. -/
def ClockFirstLevel.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ClockRules d, r.Sizes → r.LocalTests → IsForm r.F laplaceForm →
    r.κ₀ 0 = laplaceForm → ZeroLevel (r.T 0) →
  ∀ v : ℝ, r.h < v/4 → r.η < v/4 → ∀ C c : ℝ, 0 < C → 0 < c → ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ β ≥ b₀, ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 4*R ≤ R' →
  ∀ (Z : Config (Site R R) (d+1) → ℝ) (Z' : Config (Site R' R') (d+1) → ℝ),
    InitialHistoryBound r.t.τ β C c v Z → InitialHistoryBound r.t.τ β C c v Z' →
    ReferenceSymmetry r.t.τ Z' →
    IncrementMatch true r.t.τ (C*Real.exp (-c*β)) v 0
      (fun q => Real.log (Z q)) (fun q => Real.log (Z q)) →
    IncrementMatch true r.t.τ (C*Real.exp (-c*β)) v 0
      (fun q => Real.log (Z' q)) (fun q => Real.log (Z' q)) →
    IncrementMatch false r.t.τ (C*Real.exp (-c*β)) v 0
      (fun q => Real.log (Z q)) (fun q => Real.log (Z' q)) →
  ∃ K K', r.Level 0 β (initialEnergy β Z) K (initialEnergy β Z') K'
    (referenceLift R' laplaceForm K')

/-! ### The last stage -/

/-- The terminal rules on two tori: `CompactTerminalMatchedMoves` for n ≥ 4 and
`CompactTerminalReplacementMoves` for n = 3. P2:L1463–1469, L1508–1526, L1651–1684. -/
def ClockEndFamilies.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ForLocalTests d φ fun r => r.LocalTests → r.Predictions →
    ∃ K : MoveConstants, K.Positive ∧ r.EndFamilies K

/-- The marked data of the last stage: `HistoryTerminalData`, `CompactTerminalMargins`,
`RuleRaise`, `TerminalHistoryInput`, `HistoryTerminalSymmetry`, `HistoryTerminalMatch`. The margin
of the last is below the logarithm of the common constants. P2:L2457–2463, L4573–4582,
L5821–5823. -/
def ClockEnds.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ClockRules d, r.Sizes → r.LocalTests → r.Predictions →
  ∀ K : MoveConstants, K.Positive → r.EndFamilies K →
    ForMoves fun radius C P cDrop cPath => (r.withMoves radius C P cDrop cPath).Ends

end
end SigmaModel
