module

public import SigmaModel.Statements.Hist.Data

/-!
# x.hist.stepdata: the step data of the rule families satisfy the input of Section 5
(P2:L1482–1536, L1708–1769, L1809–1815, L1866–1878)

The observation step is divided into the changes of area, the smoothness of bounded rules
and the facts about the literal tests. Their assembly is
`HistoryObservationData.proof_of`.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ContDiff

namespace SigmaModel

namespace Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- The fields of `RuleProperties` which are facts about the literal domains, energy,
cutoffs and labels, with the bounds on the jets of the cutoffs (P2:L1760, L1876–1878). -/
structure StepTestFields (d : StepData X Y (Site R R) J n) (C : ℝ) : Prop where
  domains : IsOpen d.chart ∧ MeasurableSet d.running ∧ MeasurableSet d.output ∧
    d.inputSupport ⊆ d.running ∧ d.running ⊆ d.chart ∧ d.output ⊆ d.chart
  energy : Measurable d.energy ∧ SmoothOn d.energy d.chart
  normalizer : Integrable d.inWeight d.area ∧ 0 < ∫ r, d.inWeight r ∂d.area
  outputCutoffs : ∀ r ∈ d.output, ∀ z, d.cutoff z r = 1
  passOutput : ∀ r ∈ d.running, (∀ j, 0 < (d.rules j).pass r) → r ∈ d.output
  labelsAt : ∀ x, (Finset.univ.filter fun j => (d.rules j).centre = x).card ≤ C
  blockSize : ∀ x, (Finset.univ.filter fun z : X ⊕ Y => d.blockOf z = x).card ≤ C
  fineCutoff : ∀ x q V V', d.cutoff (Sum.inl x) (q, V) = d.cutoff (Sum.inl x) (q, V')
  cutoffCount : ∀ j, (Finset.univ.filter fun z =>
    (d.cutoffPatch z ∩ (d.rules j).moving).Nonempty).card ≤ C
  cutoffLocal : ∀ z r r', d.Agree (d.cutoffPatch z) r r' → d.cutoff z r = d.cutoff z r'
  cutoff : ∀ z, Measurable (d.cutoff z) ∧ SmoothOn (d.cutoff z) Set.univ ∧
    ∀ r, 0 ≤ d.cutoff z r ∧ d.cutoff z r ≤ 1
  cutoffCentre : ∀ z, d.blockOf z ∈ d.cutoffPatch z
  cutoffJets : ∀ m (I : Fin m → X ⊕ Y) v r, 1 ≤ m → m ≤ 9 → (∀ i, ‖v i‖ ≤ 1) →
    ∀ z, |jointJet (d.cutoff z) r I v| ≤ C
  cutoffOrders : ∀ m, ∃ K : ℝ, 0 < K ∧ ∀ (I : Fin m → X ⊕ Y) v r, (∀ i, ‖v i‖ ≤ 1) →
    ∀ z, |jointJet (d.cutoff z) r I v| ≤ K

end Hist

/-- x.hist.stepdata/areas, P2:L1724, L1839–1845: the changes of area of the maps and of
the fractions of the paths of blockwise rules. -/
def HistoryRuleAreas.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
  ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J],
  ∀ (d : StepData X Y (Site R R) J n) (B : ℝ), 1 ≤ B →
    (∀ j, (d.rules j).Normalized ∧ (d.rules j).Local ∧ (d.rules j).SmoothMaps B) →
    (d.hasPaths = true → ∀ j, (d.rules j).PathMaps B) →
    (d.hasPaths = true → ∀ j mark s, 0 ≤ s → s ≤ 1 → ∀ r,
      d.pathEquiv j mark s r = (d.rules j).path mark s r) →
    (∀ j mark, Measurable (d.invJac j mark) ∧
      d.area.map ((d.rules j).map mark) =
        d.area.withDensity (fun r => ENNReal.ofReal (d.invJac j mark r)) ∧
      ∀ r, 0 < d.invJac j mark r ∧ d.invJac j mark r ≤ B) ∧
    (∀ j mark r r', d.Agree (d.rules j).patch r r' →
      d.invJac j mark r = d.invJac j mark r') ∧
    (d.hasPaths = true → ∀ j mark s, 0 ≤ s → s ≤ 1 →
      d.area.map (d.pathEquiv j mark s) =
        d.area.withDensity (fun r => ENNReal.ofReal (d.pathInvJac j mark s r)) ∧
      ∀ r, 0 < d.pathInvJac j mark s r ∧ d.pathInvJac j mark s r ≤ B)

/-- x.hist.stepdata/smooth, P2:L1510–1512, L1714–1724, L1760: fixed volume smoothness and
dominated jets of bounded blockwise rules. The constants depend only on `n` and `B`. -/
def HistoryRuleSmooth.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ B : ℝ, 1 ≤ B → ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧
  ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
  ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J],
  ∀ d : StepData X Y (Site R R) J n, 1 ≤ d.b →
    (∀ j, (d.rules j).Normalized ∧ (d.rules j).Local ∧ (d.rules j).SmoothMaps B ∧
      (d.rules j).WeightBounds d.b B ∧ ((d.rules j).moving.card : ℝ) ≤ B) →
    (∀ x, ((Finset.univ.filter fun z : X ⊕ Y => d.blockOf z = x).card : ℝ) ≤ B) →
    (∀ z, SmoothOn (d.cutoff z) Set.univ) →
    (∀ m (I : Fin m → X ⊕ Y) v r, 1 ≤ m → m ≤ 9 → (∀ i, ‖v i‖ ≤ 1) →
      ∀ z, |jointJet (d.cutoff z) r I v| ≤ B) →
    (∀ m, ∃ K : ℝ, 0 < K ∧ ∀ (I : Fin m → X ⊕ Y) v r, (∀ i, ‖v i‖ ≤ 1) →
      ∀ z, |jointJet (d.cutoff z) r I v| ≤ K) →
    RuleSmooth d C P

/-- x.hist.stepdata/tests, P2:L1156–1166, L1760, L1809–1815, L1876–1878: the facts about
the literal data of an observation whose rules are a family of p.cpt.moves. -/
def HistoryObservationTests.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ t : Tests, t.Valid →
  ∀ (cτ : PassProfile (t.τ / 4) (t.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)) (L : ℕ), 10 ≤ L →
  ∀ (B c₀ cpath cnoise : ℝ) (k N : ℕ), 1 ≤ B → 0 < c₀ → 0 < cpath →
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ b : ℝ, 1 ≤ b → ∀ D : ℕ, (D : ℝ) ≤ B * (1 + Real.log b) + 1 →
  ∀ a : ObservationMoveInput n, a.g.Legal → a.g.L = L →
    CutoffGuards (R := a.g.fine) (n := n) t → CutoffGuards (R := a.g.coarse) (n := n) t →
    ContDiffOn ℝ ∞ (normalizedExtension a.I.U) (ambientChart (chart t.τ)) →
    a.g.LocalCentres t.τ a.j₀ a.S → ObservationMargins a φ t →
  ∀ θ ∈ trialRange, ∀ rules : a.Rules,
    a.Good φ t cτ cm b θ B c₀ cpath cnoise k D N (decide (4 ≤ n)) rules →
  ∀ [LinearOrder a.g.TestLabel] (E : PathEquivs rules) (budget cap : ℕ),
    let d := observationData a φ t cm b rules E budget cap
    StepTestFields d C ∧
    d.inputSupport ⊆
      {r | Ecut t.rate r.1 ≤ 3 * t.T ∧ ∀ Y, a.g.noiseChord φ r.1 r.2 Y ≤ 2 * t.ν₀} ∧
    ObservationStep a.g d φ t a.I.U a.S θ a.A

/-- The observation step, for the whole trial family with one set of path equivalences, one
budget and one cap. The constants C, P precede b, the grid, the energy and the ratio. At n = 3
the hypothesis holds with any cpath, since there are no paths. -/
def HistoryObservationData.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ t : Tests, t.Valid →
  ∀ (cτ : PassProfile (t.τ / 4) (t.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)) (L : ℕ), 10 ≤ L →
  ∀ (B c₀ cpath cnoise : ℝ) (k N : ℕ), 1 ≤ B → 0 < c₀ → 0 < cpath →
  ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧
  ∀ b : ℝ, 1 ≤ b → ∀ D : ℕ, (D : ℝ) ≤ B * (1 + Real.log b) + 1 →
  ∀ a : ObservationMoveInput n, a.g.Legal → a.g.L = L →
    CutoffGuards (R := a.g.fine) (n := n) t → CutoffGuards (R := a.g.coarse) (n := n) t →
    ContDiffOn ℝ ∞ (normalizedExtension a.I.U) (ambientChart (chart t.τ)) →
    a.g.LocalCentres t.τ a.j₀ a.S → ObservationMargins a φ t →
  ∀ (base : a.Rules) (ratios : ∀ j, (base j).RatioFamily), (∀ j, (ratios j).ContinuousJets) →
    (∀ θ ∈ trialRange, a.Good φ t cτ cm b θ B c₀ cpath cnoise k D N (decide (4 ≤ n))
      fun j => (ratios j).ruleAt θ) →
  ∀ [LinearOrder a.g.TestLabel], ∃ (E : PathEquivs base) (budget cap : ℕ),
    let d := observationData a φ t cm b base E budget cap
    TrialContinuous d ratios ∧
    ∀ θ ∈ trialRange, RuleProperties (d.trial ratios θ) C P c₀ cpath ∧
      RuleSmooth (d.trial ratios θ) C P ∧
      ObservationStep a.g (d.trial ratios θ) φ t a.I.U a.S θ a.A

/-- The last stage. The margin of the terminal tests is that of CompactTerminalMargins. -/
def HistoryTerminalData.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid → ∀ (cut : PassProfile 1 2) (a₂ : ℝ), 8 < a₂ →
  ∀ (B c₀ cpath : ℝ) (k N : ℕ), 1 ≤ B → 0 < c₀ → 0 < cpath →
  ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧
  ∀ b : ℝ, 1 ≤ b → ∀ D : ℕ, (D : ℝ) ≤ B * (1 + Real.log b) + 1 →
  ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], CutoffGuards (R := R) (n := n) t →
    (∀ q : Config (Site R R) n, (∀ e, 0 < terminalPass t.mesh 8 a₂ cut q e) →
      Ecut t.rate q < t.T / 2) →
  ∀ U : Config (Site R R) n → ℝ,
    ContDiffOn ℝ ∞ (normalizedExtension U) (ambientChart (chart t.τ)) →
  ∀ rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n,
    TerminalRuleGood t U cut a₂ b B c₀ cpath k D N (decide (4 ≤ n)) rules →
  ∀ [LinearOrder (Bond R)], ∃ (E : PathEquivs rules) (budget cap : ℕ),
    let d := terminalData t U b rules E budget cap
    RuleProperties d C P c₀ cpath ∧ RuleSmooth d C P ∧ TerminalStep d t U a₂ cut

/-- The first stage; D is fixed before b here. -/
def HistoryInitialData.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid →
  ∀ (B c₀ cpath : ℝ) (k D N M : ℕ), 1 ≤ B → 0 < c₀ → 0 < cpath →
  ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧
  ∀ b : ℝ, 1 ≤ b → ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], CutoffGuards (R := R) (n := n) t →
  ∀ rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n,
    InitialRuleGood t b B c₀ cpath k D N M rules →
  ∀ [LinearOrder (InitialLabel R)], ∃ (E : PathEquivs rules) (budget cap : ℕ),
    let d := initialData t b rules E budget cap
    RuleProperties d C P c₀ cpath ∧ RuleSmooth d C P ∧ InitialStep d t

end SigmaModel
