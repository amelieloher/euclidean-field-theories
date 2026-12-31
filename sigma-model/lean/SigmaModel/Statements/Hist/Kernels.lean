module

public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Statements.Compact.Laws

/-!
# p.cpt.history/kernel (P2:L1809–1815, L1866–1878), x.hist.omit (P2:L1885–1890)

Identification of the literal compact measures and retained reverse laws.
Noise normalization is included in the incoming joint area density.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ContDiff

namespace SigmaModel

/-- Initial compact output and input marginal, also with omitted cutoffs.
P2:L1809, L1874, L1917. -/
def HistoryInitialKernel.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests,
    ∀ (C : ℝ) (Q : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
    CutoffGuards (R := R) (n := n) t →
    ∀ d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n,
      RuleProperties d C Q c₀ cPath → RuleSmooth d C Q → InitialStep d t →
    let Z := fun q => d.Z ∅ (spinState q)
    let U := initialEnergy d.b Z
    let μ := compactLaw t d.b U
    (d.input.map Prod.fst = torusLaw d.b R R n) ∧
    d.omittedInputOn Set.univ ∅ = torusLaw d.b R R n ∧
    d.jointLaw.map (fun z => z.1.1) = μ ∧
    d.jointLaw = μ.bind (fun q => (d.weights ∅).joint (spinState q)) ∧
    ∀ D : Finset (Site R R),
      (omittedLaw t d.b U D).bind (fun q => (d.weights ∅).joint (spinState q)) =
        d.omittedJoint (initialCutoffLabels D) {r | r.1 ∈ badOutput t D}

/-- Observation output and conditional law at every coarse chart configuration.
P2:L1811–1815, L1866–1878. The formula uses bθ as the outgoing strength. -/
def HistoryObservationKernel.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ t : Tests, ∀ (C : ℝ) (Q : ℕ) (c₀ cPath : ℝ),
      1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
      CutoffGuards (R := g.fine) (n := n) t → CutoffGuards (R := g.coarse) (n := n) t →
    ∀ d : StepData g.X g.Y g.Y g.TestLabel n,
      RuleProperties d C Q c₀ cPath → RuleSmooth d C Q →
    ∀ (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
      (θ : ℝ) (a : Allocation g), 1 / 2 ≤ θ → θ ≤ 2 →
      ObservationStep g d φ t U S θ a →
      ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb n)))
        (ambientChart (chart t.τ)) →
    let Z := d.Z ∅
    let U' := g.nextEnergy φ t d.b (d.b * θ) U S Z
    let μ := compactLaw t (d.b * θ) U'
    let reverseLaw := g.reverseJoint φ t d.b U S (d.weights ∅)
    (d.input.map Prod.fst = compactLaw t d.b U) ∧
    (∀ D, d.omittedInputOn {q | Ecut t.rate q < 8 * t.T} D = omittedLaw t d.b U D) ∧
    (∀ V ∈ chart t.τ, 0 < g.regularFactor φ t d.b U S Z V ∧
      IsProbabilityMeasure (g.conditionalFine φ t d.b U S Z V) ∧
      IsProbabilityMeasure (reverseLaw V) ∧
      Real.exp (-d.b * θ * U' V) = g.regularFactor φ t d.b U S Z V) ∧
    ContDiffOn ℝ ∞ (normalizedExtension U') (ambientChart (chart t.τ)) ∧
    (∀ A : Set (State g.X g.Y n × d.Collection), MeasurableSet A →
      Measurable (fun V : (chart t.τ : Set (Config g.Y n)) => reverseLaw V A)) ∧
    d.jointLaw.map (fun z => z.1.2) = μ ∧ d.jointLaw = μ.bind reverseLaw ∧
    ∀ D : Finset g.Y, (omittedLaw t (d.b * θ) U' D).bind reverseLaw =
      d.omittedJoint (observationCutoffLabels g D) {r | r.2 ∈ badOutput t D}

/-- Terminal compact output with the incoming compact normalizer Z_J.
P2:L1887–1890. -/
def HistoryTerminalKernel.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests,
    ∀ (C : ℝ) (Q : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (Bond R)],
      CutoffGuards (R := R) (n := n) t →
    ∀ d : StepData (Site R R) Empty (Site R R) (Bond R) n,
      RuleProperties d C Q c₀ cPath → RuleSmooth d C Q →
    ∀ (U : Config (Site R R) n → ℝ) (a₂ : ℝ) (f : PassProfile 1 2),
      TerminalStep d t U a₂ f →
    let Z := fun q => d.Z ∅ (spinState q)
    let μ := terminalLaw t d.b U Z (fun e q => terminalPass t.mesh 8 a₂ f q e)
    d.input.map Prod.fst = compactLaw t d.b U ∧
    (∀ D, d.omittedInputOn {q | Ecut t.rate q < 8 * t.T} D = omittedLaw t d.b U D) ∧
    d.jointLaw.map (fun z => z.1.1) = μ ∅ ∧
    ∀ D : Finset (Bond R),
      (μ D).bind (fun q => (d.weights ∅).joint (spinState q)) =
        d.omittedJoint D Set.univ


/-- Smooth regular integral on a coarse chart with residual support strictly
inside the fine chart. P2:L1876–1878, L2481, L2501, L2602.
In Section 6 take ρ = 2τ and ρ' = τ/2. -/
def HistoryRegularIntegral.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ t : Tests, t.Valid → ∀ (C : ℝ) (Q : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
    ∀ d : StepData g.X g.Y g.Y g.TestLabel n,
      RuleProperties d C Q c₀ cPath → RuleSmooth d C Q →
      d.chart = {r | r.1 ∈ chart t.τ} →
    ∀ (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (ρ ρ' : ℝ),
      0 < ρ → 0 < ρ' → ρ' < t.τ →
      ContDiffOn ℝ ∞ (normalizedExtension U) (ambientChart (chart t.τ)) →
      ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb n)))
        (ambientChart (chart ρ)) →
      (∀ V ∈ chart ρ, ∀ q, (∀ x, residualChord q (S V) x ≤ 2 * t.σ) →
        q ∈ chart ρ' ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖) →
    let Z := d.Z ∅
    let I := g.regularFactor φ t d.b U S Z
    ContDiffOn ℝ ∞ (normalizedExtension I) (ambientChart (chart ρ)) ∧
    ∀ V ∈ chart ρ, IntegrableOn (fun q => g.regularIntegrand φ t d.b U S Z q V)
      (chart t.τ) (productUnif g.X n) ∧ 0 < I V ∧
      IsProbabilityMeasure (g.conditionalFine φ t d.b U S Z V)

end SigmaModel


