module

public import SigmaModel.Defs.Stiff.Construction
public import SigmaModel.Defs.Stiff.Comparison
public import SigmaModel.Defs.Hist.Trial
public import SigmaModel.Statements.Hist.Data
public import SigmaModel.Statements.Stiff.ClockSteps
public import SigmaModel.Statements.Stiff.Regular

/-!
# t.grad.scales, proof P2:L2973–3032: the data and the estimates of one stage

The construction of the clock is divided into a part without chains (one step of an actual and a
reference grid, for fixed rules) and the bookkeeping of the chain. Every predicate below is a
property of fixed rules; its thresholds for the strength and the side depend on all rules.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred
open scoped ENNReal Matrix ContDiff

namespace SigmaModel.Stiff

noncomputable section

/-! ### The data of one stage -/

/-- The marked data of an observation stage of one grid. -/
structure StageData (g : Grid) (d : ℕ) extends MarkedStage g.X g.Y g.Y g.TestLabel (d+1) where
  /-- The centres S. -/
  centres : Config g.Y (d+1) → Config g.X (d+1)
  /-- The allocation of the tests. -/
  allocation : Allocation g

/-- The history partition function of the stage. -/
def StageData.Z {g : Grid} {d : ℕ} (N : StageData g d) :
    Config g.X (d+1) × Config g.Y (d+1) → ℝ :=
  letI := N.order
  N.data.Z ∅

/-- The history partition function of the first and of the last stage. -/
def endZ {R n : ℕ} [NeZero R] {J : Type} [Fintype J]
    (N : MarkedStage (Site R R) Empty (Site R R) J n) (q : Config (Site R R) n) : ℝ :=
  letI := N.order
  N.data.Z ∅ (Hist.spinState q)

/-- All block translations act on the marked data, with wrap. P2:L1864, L2993. -/
def StageData.Translations {g : Grid} {d : ℕ} (N : StageData g d) : Prop :=
  letI := N.order
  ∀ v : g.Y, ∃ S : Hist.StepSymmetry N.data, S.Valid N.data ∧
    (∀ y, S.observation y = y + v) ∧
    ∀ x, S.fine x = x + (((g.L * v.1.val : ℕ) : ZMod g.fine),
      ((g.L * v.2.val : ℕ) : ZMod g.fine))

variable {d : ℕ} (r : ClockRules d)

/-- Two grids of the same level: g is actual, g' is the reference. P2:L2762, L2976–2980. -/
structure ClockRules.Pair (g g' : Grid) : Prop where
  legal : g.Legal ∧ g'.Legal
  block : g.L = r.L ∧ g'.L = r.L
  reference : g'.remainder = 0
  room : 4*g.fine ≤ g'.fine ∧ 4*g.coarse ≤ g'.coarse
  margin : 1000*(r.s₀+1) ≤ g.coarse

/-- The errors against the trajectory of Paper 1 at one level, P2:L2978–2991, L3022–3030. -/
def ClockRules.Jets (k : ℕ) (b : ℝ) {R : ℕ} [NeZero R]
    (U : Config (Site R R) (d+1) → ℝ) (κ : Lattice → ℝ) : Prop :=
  let S := ((r.T k).eval b⁻¹).fold (Periods.square R R)
  driftStripNorm (fun y => κ y - ((r.T k).eval b⁻¹).K 0 y) r.h ≤
    ENNReal.ofReal (r.e 2 * b⁻¹^(5/2 : ℝ)) ∧
  driftTensorNorm (fun x y => siteDist x y) r.h₁ (poleJet (m := 4) (d := d) U - S.F) ≤
    ENNReal.ofReal (r.e 4 * b⁻¹^(3/2 : ℝ)) ∧
  driftTensorNorm (fun x y => siteDist x y) r.h₁ (poleJet (m := 6) (d := d) U - S.G) ≤
    ENNReal.ofReal (r.e 6 * b⁻¹^(1/2 : ℝ))

/-- The estimates of level k for an actual energy (U,K) and a reference energy (U',K') with the
plane kernel κ. These are the fields `levels` and `jets` of `Chain.Reached`. P2:L2355–2383. -/
structure ClockRules.Level (k : ℕ) (b : ℝ) {R R' : ℕ} [NeZero R] [NeZero R']
    (U : Config (Site R R) (d+1) → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (U' : Config (Site R' R') (d+1) → ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ)
    (κ : Lattice → ℝ) : Prop where
  actual : StepRegular r.t.τ r.csp b r.M r.M' r.p U K ∧
    IncrementMatch true r.t.τ 1 r.η r.s₀ U U
  reference : StepRegular r.t.τ r.csp b r.M r.M' r.p U' K' ∧
    IncrementMatch true r.t.τ 1 r.η r.s₀ U' U'
  symmetry : ReferenceSymmetry r.t.τ U'
  pair : IncrementMatch false r.t.τ 1 r.η r.s₀ U U'
  bound : ReferenceBound r.F r.h r.CL b κ (r.κ₀ k)
  kernel : K' = planeFold R' (convKer κ)
  strip : StripBound r.L r.α r.A r.E r.cK K (planeFold R (convKer κ))
  affine : 0 < k → driftAffine κ = 1
  jets : r.Jets k b U' κ
  /-- At level zero the affine coefficient is not one. The error has the constant 1, which is
  chosen before the constants of the jets. P2:L2993. -/
  first : k = 0 → driftStripNorm (κ - laplaceForm) r.h ≤ ENNReal.ofReal (b^(-(5/2 : ℝ)))

/-- The local properties of one observation stage with the ratio θ of the strengths, as in the
field `steps` of `Chain.Reached`. P2:L1968–1980, L2440–2463. -/
structure ClockRules.Stage {g : Grid} (b θ : ℝ) (I : Incoming g (d+1))
    (N : StageData g d) : Prop where
  rules : letI := N.order
    Hist.RuleProperties N.data r.Cmove r.Pmove r.cDrop r.cPath ∧
      Hist.RuleSmooth N.data r.Cmove r.Pmove
  inputs : letI := N.order
    StageInputs N.data r.Cmove r.Pmove r.α r.s₀ r.radius (decide (4 ≤ d+1))
  step : letI := N.order
    Hist.ObservationStep g N.data r.φ r.t I.U N.centres θ N.allocation
  allocation : N.allocation.Bounds
  strength : N.data.b = b
  centres : ∃ Sstar, CompactCentreEstimates g r.φ I b r.t.τ r.t.kpen r.t.δ r.t.σ
    r.Cc r.ac r.Ader r.j Sstar N.centres

/-! ### What the sources give for fixed rules -/

/-- Facts on the tests alone, at every side. P2:L980–988, L1465–1469, L1895–1914. -/
structure ClockRules.LocalTests : Prop where
  valid : r.t.Valid
  guards : ∀ R : ℕ, ∀ [NeZero R], 3 ≤ R → Hist.CutoffGuards (R := R) (n := d+1) r.t
  reserved : ∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u
  mesh : 2 ≤ r.t.mesh
  small : ∀ R : ℕ, ∀ [NeZero R], 3 ≤ R → ∀ q : Config (Site R R) (d+1),
    (∀ e : Bond R, chord q e ≤ r.a₃ / r.t.mesh) →
      q ∈ chart (r.t.τ/8) ∧ Ecut r.t.rate q < r.t.T/2

/-- l.clk.pred at the constants of the rules, on every legal grid. P2:L2363–2379. -/
def ClockRules.Predictions : Prop :=
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, ∀ g : Grid, g.Legal → g.L = r.L →
  ∀ (k : ℕ) (κ : Lattice → ℝ) (K : Matrix g.X g.X ℝ),
    ReferenceBound r.F r.h r.CL b κ (r.κ₀ k) → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
    StripBound r.L r.α r.A r.E r.cK K (planeFold g.fine (convKer κ)) →
    IsQuadratic r.c r.B r.csp K ∧
    IsQuadratic r.c r.B r.csp (planeFold g.fine (convKer κ)) ∧
    SparseDefect r.ε r.csp K (planeFold g.fine (convKer κ)) ∧
    (g.A r.φ K).transpose = g.A r.φ K ∧
    (∀ f, r.c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤ quadratic (g.A r.φ K) f) ∧
    (∀ x, ∑ y, |g.A r.φ K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (r.aPred * siteDist x y / g.L) ≤ r.B) ∧
    g.A r.φ K * g.P r.φ K = (g.Q r.φ).transpose ∧
    g.PredictionBound r.φ K r.aPred r.B ∧ (∀ x, ∑ Y, g.P r.φ K x Y = 1) ∧
    ∀ x y, |g.C r.φ K x y| ≤ r.B * (g.L : ℝ)^2 * Real.exp (-r.aPred * siteDist x y / g.L)

/-- The agreement of the centres of two grids. P2:L1029–1093. -/
def CentresAgree (g g' : Grid) (d : ℕ) (τ : ℝ) (smin : ℕ) (same : Bool)
    (S : Config g.Y (d+1) → Config g.X (d+1)) (S' : Config g'.Y (d+1) → Config g'.X (d+1)) :
    Prop :=
  ∀ V ∈ chart (4*τ), ∀ V' ∈ chart (4*τ), ∀ x x' s, smin ≤ s →
    ∀ m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s,
      m.sameGrid = same → g.MatchedSites g' x x' s m → m.agree V V' → S V x = S' V' x'

/-- Simultaneous centres of a pair. They do not depend on the ratio θ. P2:L1029–1093. -/
structure ClockRules.CentrePair {g g' : Grid} (b : ℝ) (I : Incoming g (d+1))
    (I' : Incoming g' (d+1)) (S : Config g.Y (d+1) → Config g.X (d+1))
    (S' : Config g'.Y (d+1) → Config g'.X (d+1)) : Prop where
  actual : ∃ Sstar, CompactCentreEstimates g r.φ I b r.t.τ r.t.kpen r.t.δ r.t.σ
    r.Cc r.ac r.Ader r.j Sstar S
  reference : ∃ Sstar, CompactCentreEstimates g' r.φ I' b r.t.τ r.t.kpen r.t.δ r.t.σ
    r.Cc r.ac r.Ader r.j Sstar S'
  symmetric : g'.ReferenceCentres r.t.τ S'
  agree : CentresAgree g g d r.t.τ (r.s₀/100) true S S ∧
    CentresAgree g' g' d r.t.τ (r.s₀/100) true S' S' ∧
    CentresAgree g g' d r.t.τ (r.s₀/100) false S S'

/-- The marked data and the conditional data of one grid for all trial ratios. The second
derivatives of the output at a pole are continuous in the ratio, which the fixed point needs.
P2:L3009–3014. -/
structure ClockRules.Trial {g : Grid} (b : ℝ) (I : Incoming g (d+1)) (Ch ch vh : ℝ)
    (N : ℝ → StageData g d) (W : ℝ → ConditionalData g d) : Prop where
  stage : ∀ θ ∈ Hist.trialRange, r.Stage b θ I (N θ)
  data : ∀ θ ∈ Hist.trialRange, (W θ).φ = r.φ ∧ (W θ).tests = r.t ∧ (W θ).b = b ∧
    (W θ).incoming = I ∧ (W θ).centres = (N θ).centres ∧ (W θ).Z = (N θ).Z
  input : ∀ θ ∈ Hist.trialRange,
    (W θ).Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh r.M r.Ader r.j
  continuous : ∀ (e : Sph (d+1)) (J : Fin 2 → g.Y) (v : Fin 2 → Amb (d+1)),
    ContinuousOn (fun θ => jet (fun V => θ * (W θ).output θ V) (fun _ => e) J v)
      Hist.trialRange

/-! ### The first and the last stage -/

/-- The first stage on one torus, as in the field `initial` of `Chain.Reached`. -/
structure ClockRules.First {R : ℕ} [NeZero R] (β : ℝ)
    (N : MarkedStage (Site R R) Empty (Site R R) (InitialLabel R) (d+1)) : Prop where
  rules : letI := N.order
    Hist.RuleProperties N.data r.Cmove r.Pmove r.cDrop r.cPath ∧
      Hist.RuleSmooth N.data r.Cmove r.Pmove
  inputs : letI := N.order
    StageInputs N.data r.Cmove r.Pmove r.α r.s₀ r.radius true
  step : letI := N.order
    Hist.InitialStep N.data r.t
  strength : N.data.b = β

/-- All translations act on the marked data of the first stage. P2:L2993. -/
def FirstTranslations {R n : ℕ} [NeZero R]
    (N : MarkedStage (Site R R) Empty (Site R R) (InitialLabel R) n) : Prop :=
  letI := N.order
  ∀ v : Site R R, ∃ S : Hist.StepSymmetry N.data, S.Valid N.data ∧ ∀ x, S.fine x = x + v

/-- u.clk.initial on a pair of tori. P2:L2817, L2890–2901, L2993. -/
def ClockRules.Starts : Prop :=
  ∃ (b₀ B₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧
  ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 4*R ≤ R' →
  ∀ β ≥ b₀, B₀*(1+Real.log β)^m ≤ R →
  ∃ (N : MarkedStage (Site R R) Empty (Site R R) (InitialLabel R) (d+1))
    (N' : MarkedStage (Site R' R') Empty (Site R' R') (InitialLabel R') (d+1))
    (K : Matrix (Site R R) (Site R R) ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ),
    r.First β N ∧ r.First β N' ∧ FirstTranslations N' ∧
    (∀ q ∈ chart r.t.τ, 0 < endZ N q) ∧ (∀ q ∈ chart r.t.τ, 0 < endZ N' q) ∧
    r.Level 0 β (initialEnergy β (endZ N)) K (initialEnergy β (endZ N')) K'
      (referenceLift R' laplaceForm K')

/-- The last stage on one torus, with the fields of `Chain.Appended`. P2:L4573–4582. -/
structure ClockRules.Last {R : ℕ} [NeZero R] (b : ℝ) (U : Config (Site R R) (d+1) → ℝ)
    (N : MarkedStage (Site R R) Empty (Site R R) (Bond R) (d+1)) : Prop where
  rules : letI := N.order
    Hist.RuleProperties N.data r.Cmove r.Pmove r.cDrop r.cPath ∧
      Hist.RuleSmooth N.data r.Cmove r.Pmove
  inputs : letI := N.order
    StageInputs N.data r.Cmove r.Pmove r.α r.s₀ r.radius (decide (4 ≤ d+1))
  step : letI := N.order
    Hist.TerminalStep N.data r.t U r.a₂ r.cut
  strength : N.data.b = b

/-- The two clauses of `Chain.TerminalMatched`. P2:L1463, L5821–5823. -/
def ClockRules.LastMatched {R R' : ℕ} [NeZero R] [NeZero R'] (b : ℝ)
    (N : MarkedStage (Site R R) Empty (Site R R) (Bond R) (d+1))
    (N' : MarkedStage (Site R' R') Empty (Site R' R') (Bond R') (d+1)) : Prop :=
  letI := N.order
  letI := N'.order
  (∀ v : Site R' R', v.1.val % r.t.mesh = 0 → v.2.val % r.t.mesh = 0 →
    ∃ S : Hist.StepSymmetry N'.data, S.Valid N'.data ∧ ∀ x, S.fine x = x + v) ∧
  ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (l : ℕ), A.Nonempty →
    10 * (Nat.ceil (Hist.logarithmic r.Cmove r.Pmove b) + r.s₀ + 1) ≤ l →
    ∀ m : Compact.Match A A' l, m.sameGrid = false → Chain.terminalAligned r.t.mesh m →
      ∃ p : RulePatchMap N.data.block N.data.obsBlock N'.data.block N'.data.obsBlock m,
        Nonempty (Hist.MatchedRules N.data N'.data p)

/-- Terminal rules on a pair of tori at any level. P2:L1463–1469, L4573–4582, L5821–5823. -/
def ClockRules.Ends : Prop :=
  ∃ (b₀ B₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧
  ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 4*R ≤ R' → r.t.mesh ∣ R' →
  ∀ b ≥ b₀, B₀*(1+Real.log b)^m ≤ R →
  ∀ (k : ℕ) (U : Config (Site R R) (d+1) → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (U' : Config (Site R' R') (d+1) → ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ)
    (κ : Lattice → ℝ), r.Level k b U K U' K' κ →
  ∃ (N : MarkedStage (Site R R) Empty (Site R R) (Bond R) (d+1))
    (N' : MarkedStage (Site R' R') Empty (Site R' R') (Bond R') (d+1)),
    r.Last b U N ∧ r.Last b U' N' ∧ r.LastMatched b N N'

end
end SigmaModel.Stiff
