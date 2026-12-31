module

public import SigmaModel.Defs.Stiff.Systems
public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Statements.Drift.Map

/-!
# t.grad.scales: one step of a pair of grids, the geometry of a schedule, the trajectory
P2:L2976–3058. Every property is one of fixed rules, and its thresholds for the strength and the
side depend on all rules.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Hist
open scoped ENNReal Matrix ContDiff

namespace SigmaModel.Stiff

noncomputable section

section Step

variable {d : ℕ} (r : ClockRules d)

/-- One complete step: given the estimates of level k on a pair of grids there are a common ratio
θ, marked stages and the estimates of level k+1. P2:L2976–3032. -/
def ClockRules.Steps (Cinc ρ : ℝ) : Prop :=
  ∃ (b₀ B₀ c₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧ 0 < c₀ ∧
  ∀ g g' : Grid, r.Pair g g' → ∀ b ≥ b₀,
    B₀*(1+Real.log b)^m ≤ g.coarse → Real.exp (-c₀*g'.coarse) ≤ b⁻¹^2 →
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ →
  ∃ θ ∈ Hist.trialRange, ∃ (N : StageData g d) (N' : StageData g' d) (κ' : Lattice → ℝ)
      (K₁ : Matrix g.Y g.Y ℝ) (K₁' : Matrix g'.Y g'.Y ℝ),
    r.Stage b θ I N ∧ r.Stage b θ I' N' ∧
    g'.ReferenceCentres r.t.τ N'.centres ∧ N'.Translations ∧
    (∀ V ∈ chart r.t.τ, 0 < g.regularFactor r.φ r.t b I.U N.centres N.Z V) ∧
    (∀ V ∈ chart r.t.τ, 0 < g'.regularFactor r.φ r.t b I'.U N'.centres N'.Z V) ∧
    (∀ Y Z, |θ * K₁ Y Z - GridSchur g r.φ I.K Y Z| ≤
      r.CL / b * Real.exp (-r.csp * siteDist Y Z)) ∧
    (∀ Y Z, |θ * K₁' Y Z - GridSchur g' r.φ I'.K Y Z| ≤
      r.CL / b * Real.exp (-r.csp * siteDist Y Z)) ∧
    r.Level (k+1) (θ*b)
      (g.nextEnergy r.φ r.t b (θ*b) I.U N.centres N.Z) K₁
      (g'.nextEnergy r.φ r.t b (θ*b) I'.U N'.centres N'.Z) K₁' κ' ∧
    |θ*b - b + stiffGamma (d+1) r.L + stiffGamma (d+1) r.L / (2*Real.pi*b)| ≤
      Cinc * (ρ^k + b^(-(3/2 : ℝ)))


/-- l.cpt.centres at the constants of the rules. -/
def ClockRules.Centres : Prop :=
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ g g' : Grid, r.Pair g g' → ∀ b ≥ b₀,
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ → ∃ S S', r.CentrePair b I I' S S'

/-- p.grad.regular at the constants of the rules; the rate of the errors exceeds 4 csp. The
profiles of `ConditionalData` do not occur in the conclusion. P2:L2594–2605. -/
def ClockRules.Energies (Creg rate Ch ch vh : ℝ) : Prop :=
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ g : Grid, g.L = r.L → ∀ D : ConditionalData g d,
    D.φ = r.φ → D.tests = r.t → b₀ ≤ D.b →
    D.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh r.M r.Ader r.j →
  ∀ θ ∈ Hist.trialRange, D.outputRegular θ ∧ ∃ K₁ : Matrix g.Y g.Y ℝ,
    StepRegular r.t.τ r.csp (θ*D.b) r.M r.M' r.p (D.output θ) K₁ ∧
    K₁.transpose = K₁ ∧ (∀ Y, ∑ Z, K₁ Y Z = 0) ∧ RegularJetErrors D θ Creg rate K₁

/-- p.grad.grids, the increments, at the constants of the rules. P2:L2873–2885. -/
def ClockRules.Increments (Ch ch vh : ℝ) : Prop :=
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ g g' : Grid, g.L = r.L → g'.L = r.L →
    100*r.s₀ ≤ min g.coarse g'.coarse →
  ∀ (D : ConditionalData g d) (D' : ConditionalData g' d),
    D.φ = r.φ → D'.φ = r.φ → D.tests = r.t → D'.tests = r.t → D.b = D'.b → b₀ ≤ D.b →
    D.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh r.M r.Ader r.j →
    D'.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh r.M r.Ader r.j →
  ∀ same : Bool, (same = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
    (same = false → 4*g.fine ≤ g'.fine ∧ 4*g.coarse ≤ g'.coarse ∧ g'.remainder = 0) →
    IncrementMatch same r.t.τ 1 r.η r.s₀ D.incoming.U D'.incoming.U →
    CentreAgreement D D' same (r.s₀/100) → HistoryIncrement D D' same Ch ch vh →
  ∀ θ ∈ Hist.trialRange, IncrementMatch same r.t.τ 1 r.η r.s₀ (D.output θ) (D'.output θ)

/-- The new plane kernel is close to the Schur form of the old one, in the form asked by
`GridStrip`. The inverse on the plane is unique among the kernels with this bound. -/
def ClockRules.SchurClose (g' : Grid) (b θ : ℝ) (κ κ' : Lattice → ℝ) : Prop :=
  ∀ (C : Lattice → Lattice → ℝ) (a B : ℝ), 0 < a → g'.IsLiftInverse r.φ (convKer κ) C →
    (∀ x y, |C x y| ≤ B * Real.exp (-a*stepNorm (x-y))) →
    driftStripNorm (fun y => θ * κ' y - LiftSchur g' r.φ C 0 y) r.h ≤ ENNReal.ofReal (r.CL/b)

/-- The common ratio and the reference kernel. The hypotheses concern the reference grid only:
the estimates of level k and, for every trial ratio, the regular energy of the step. The ratio is
the fixed point of the affine normalization. P2:L2995–3032. -/
def ClockRules.Ratios (Creg rate Cinc ρ : ℝ) : Prop :=
  ∃ b₀ c₀ : ℝ, 1 ≤ b₀ ∧ 0 < c₀ ∧
  ∀ g' : Grid, g'.Legal → g'.L = r.L → g'.remainder = 0 →
  ∀ b ≥ b₀, Real.exp (-c₀*g'.coarse) ≤ b⁻¹^2 →
  ∀ (k : ℕ) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    StepRegular r.t.τ r.csp b r.M r.M' r.p I'.U I'.K → ReferenceSymmetry r.t.τ I'.U →
    ReferenceBound r.F r.h r.CL b κ (r.κ₀ k) → I'.K = planeFold g'.fine (convKer κ) →
    (0 < k → driftAffine κ = 1) → r.Jets k b I'.U κ →
    (k = 0 → driftStripNorm (κ - laplaceForm) r.h ≤ ENNReal.ofReal (b^(-(5/2 : ℝ)))) →
  ∀ (W : ℝ → ConditionalData g' d) (K₁ : ℝ → Matrix g'.Y g'.Y ℝ),
    (∀ θ ∈ Hist.trialRange, (W θ).φ = r.φ ∧ (W θ).tests = r.t ∧ (W θ).b = b ∧
      (W θ).incoming = I' ∧ (W θ).outputRegular θ ∧
      ReferenceSymmetry r.t.τ ((W θ).output θ) ∧
      StepRegular r.t.τ r.csp (θ*b) r.M r.M' r.p ((W θ).output θ) (K₁ θ) ∧
      (K₁ θ).transpose = K₁ θ ∧ (∀ Y, ∑ Z, K₁ θ Y Z = 0) ∧
      RegularJetErrors (W θ) θ Creg rate (K₁ θ)) →
    (∀ Y Z, ContinuousOn (fun θ => θ * K₁ θ Y Z) Hist.trialRange) →
  ∃ θ ∈ Hist.trialRange, ∃ κ' : Lattice → ℝ,
    ReferenceBound r.F r.h r.CL (θ*b) κ' (r.κ₀ (k+1)) ∧
    K₁ θ = planeFold g'.coarse (convKer κ') ∧ driftAffine κ' = 1 ∧
    r.Jets (k+1) (θ*b) ((W θ).output θ) κ' ∧ r.SchurClose g' b θ κ κ' ∧
    |θ*b - b + stiffGamma (d+1) r.L + stiffGamma (d+1) r.L / (2*Real.pi*b)| ≤
      Cinc * (ρ^k + b^(-(3/2 : ℝ)))

/-- e.clk.strip for the new level. P2:L2887–2940. -/
def ClockRules.Strips (Creg rate : ℝ) : Prop :=
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ g g' : Grid, r.Pair g g' → ∀ b ≥ b₀,
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ →
  ∀ θ ∈ Hist.trialRange, ∀ (U₁ : Config g.Y (d+1) → ℝ) (K₁ : Matrix g.Y g.Y ℝ)
    (U₁' : Config g'.Y (d+1) → ℝ) (κ' : Lattice → ℝ),
    StepRegular r.t.τ r.csp (θ*b) r.M r.M' r.p U₁ K₁ →
    StepRegular r.t.τ r.csp (θ*b) r.M r.M' r.p U₁' (planeFold g'.coarse (convKer κ')) →
    IncrementMatch false r.t.τ 1 r.η r.s₀ U₁ U₁' → ReferenceSymmetry r.t.τ U₁' →
    ReferenceBound r.F r.h r.CL (θ*b) κ' (r.κ₀ (k+1)) → r.SchurClose g' b θ κ κ' →
    (∀ Y Z, |(θ • K₁ - GridSchur g r.φ I.K) Y Z| ≤
      Creg / b * Real.exp (-rate * siteDist Y Z)) →
    StripBound r.L r.α r.A r.E r.cK K₁ (planeFold g.coarse (convKer κ'))


/-- The trial data of a pair of grids, with the agreement which the increments use. -/
structure ClockRules.TrialPair {g g' : Grid} (b : ℝ) (I : Incoming g (d+1))
    (I' : Incoming g' (d+1)) (Ch ch vh : ℝ) (N : ℝ → StageData g d) (N' : ℝ → StageData g' d)
    (W : ℝ → ConditionalData g d) (W' : ℝ → ConditionalData g' d) : Prop where
  actual : r.Trial b I Ch ch vh N W
  reference : r.Trial b I' Ch ch vh N' W'
  centres : ∀ θ ∈ Hist.trialRange, CentreAgreement (W θ) (W θ) true (r.s₀/100) ∧
    CentreAgreement (W' θ) (W' θ) true (r.s₀/100) ∧
    CentreAgreement (W θ) (W' θ) false (r.s₀/100)
  histories : ∀ θ ∈ Hist.trialRange, HistoryIncrement (W θ) (W θ) true Ch ch vh ∧
    HistoryIncrement (W' θ) (W' θ) true Ch ch vh ∧
    HistoryIncrement (W θ) (W' θ) false Ch ch vh
  symmetric : ∀ θ ∈ Hist.trialRange, g'.ReferenceCentres r.t.τ (N' θ).centres ∧
    (N' θ).Translations ∧ ReferenceSymmetry r.t.τ ((W' θ).output θ)

/-- p.cpt.moves and p.cpt.history for one step at all trial ratios. P2:L2800–2817, L3009. -/
def ClockRules.Trials (Ch ch vh : ℝ) : Prop :=
  ∃ (b₀ B₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧ ∀ g g' : Grid, r.Pair g g' → ∀ b ≥ b₀,
    B₀*(1+Real.log b)^m ≤ g.coarse →
  ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
    r.Level k b I.U I.K I'.U I'.K κ → ∃ N N' W W', r.TrialPair b I I' Ch ch vh N N' W W'

end Step

/-- The geometry of all levels of a schedule: legal grids, the reference sides, and sides above a
power of 1+log b for every strength b which can occur at the level, or at the level before.
P2:L2976–2980. -/
structure ScheduleRoom (s : Schedule) (hs : s.Valid) (B c C' : ℝ) (m : ℕ) : Prop where
  legal : ∀ ref (i : Fin s.J), (s.grid hs ref i).Legal
  reference : ∀ i : Fin s.J, (s.grid hs true i).remainder = 0
  larger : ∀ i ≤ s.J, 4*s.sideAt false i ≤ s.sideAt true i ∧ s.mesh ∣ s.sideAt true i
  start : B*(1+Real.log s.β)^m ≤ s.sideAt false 0
  side : ∀ i ≤ s.J, ∀ b : ℝ, 1 ≤ b → b ≤ C'*(s.H+(s.J-i : ℕ)+1) →
    B*(1+Real.log b)^m ≤ s.sideAt false i ∧ Real.exp (-c*s.sideAt true i) ≤ b⁻¹^2

theorem ScheduleRoom.mono {s : Schedule} {hs : s.Valid} {B c C' B₁ c₁ C₁ : ℝ} {m m₁ : ℕ}
    (h : ScheduleRoom s hs B c C' m) (hB : B₁ ≤ B) (hB₁ : 0 ≤ B₁) (hc : c ≤ c₁) (hC : C₁ ≤ C')
    (hm : m₁ ≤ m) : ScheduleRoom s hs B₁ c₁ C₁ m₁ where
  legal := h.legal
  reference := h.reference
  larger := h.larger
  start := by
    refine le_trans ?_ h.start
    have h1 : 1 ≤ 1 + Real.log s.β := by
      have := Real.log_nonneg (hs.2.2.2.2.1.trans hs.2.2.2.2.2.1); linarith
    have h2 : (1 + Real.log s.β)^m₁ ≤ (1 + Real.log s.β)^m := pow_le_pow_right₀ h1 hm
    exact mul_le_mul hB h2 (by positivity) (hB₁.trans hB)
  side i hi b hb hbC := by
    have hH : 0 ≤ s.H+(s.J-i : ℕ)+1 := by
      have := hs.2.2.2.2.1; positivity
    obtain ⟨h1, h2⟩ := h.side i hi b hb (hbC.trans (mul_le_mul_of_nonneg_right hC hH))
    refine ⟨le_trans ?_ h1, le_trans ?_ h2⟩
    · have h3 : 1 ≤ 1 + Real.log b := by have := Real.log_nonneg hb; linarith
      have h4 : (1 + Real.log b)^m₁ ≤ (1 + Real.log b)^m := pow_le_pow_right₀ h3 hm
      exact mul_le_mul hB h4 (by positivity) (hB₁.trans hB)
    · refine Real.exp_le_exp.mpr ?_
      have : (0 : ℝ) ≤ s.sideAt true i := Nat.cast_nonneg _
      nlinarith

/-- The trajectory of Paper 1 at a fixed side L with all bounds which the clock uses.
P2:L2978–2991. -/
structure IsReferenceTrajectory {d : ℕ} (φ : ℝ → ℝ) (F : FormClass) (h : ℝ) (L : ℕ) [NeZero L]
    (κ₀ : ℕ → Lattice → ℝ) (polys : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
    (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ) (B ρ : ℝ) : Prop where
  start : κ₀ 0 = laplaceForm
  forms : ∀ i, IsForm F (κ₀ i)
  trajectory : IsDriftMapTrajectory φ L κ₀ polys T M α ζ
  zero : ZeroLevel (T 0)
  constants : 1 ≤ B ∧ 0 < ρ ∧ ρ < 1
  jets : ∀ i, IsDriftJetLocal h (T i) ∧
    driftSeriesNorm h (T i) ⟨0,0,0⟩ ≤ ENNReal.ofReal B ∧ |α i| + |ζ i| ≤ B
  rate : ∀ i, |α i + stiffGamma (d+1) L| + |ζ i + stiffGamma (d+1) L / (2*Real.pi)| ≤ B*ρ^i

/-- All that one step of a pair of grids takes from the sources, for fixed rules. -/
def ClockRules.Supplies {d : ℕ} (r : ClockRules d) (Cinc ρ : ℝ) : Prop :=
  r.Sizes ∧ r.LocalTests ∧ r.Predictions ∧ r.Starts ∧ r.Ends ∧
  ∃ Creg rate Ch ch vh : ℝ, 0 < Creg ∧ Creg ≤ r.CL ∧ 4*r.csp < rate ∧ 0 < Ch ∧ 0 < ch ∧ 0 < vh ∧
    r.Trials Ch ch vh ∧ r.Energies Creg rate Ch ch vh ∧ r.Increments Ch ch vh ∧
    r.Ratios Creg rate Cinc ρ ∧ r.Strips Creg rate

/-- The order of the constants of `CompactClockConstruction.Stmt` with an arbitrary conclusion
on the rules. P2:L2345–2350, L2947–2971. -/
def ForClockRules (Q : (d : ℕ) → ClockRules d → ℝ → ℝ → Prop) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ : ℝ → ℝ, IsBump φ → ∀ a₂Min : ℝ,
  ∃ (F : FormClass) (c B aPred h cK csp η α A E ε : ℝ),
    0 < h ∧ h < F.rate/4 ∧ 0 < cK ∧ 0 < csp ∧ 0 < η ∧ 0 < α ∧
    8*csp < cK ∧ cK < h/4 ∧ α < cK/8 ∧ α < η/100 ∧ α ≤ csp/2 ∧ α ≤ 1/2 ∧
    0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < B ∧ 0 < aPred ∧ 0 < ε ∧
  ∃ L₀ : ℕ, 1000000 < L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L →
    8 ≤ L*min cK (min csp η) →
  ∃ (κ₀ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ),
    κ₀ 0 = laplaceForm ∧ (∀ i, IsForm F (κ₀ i)) ∧
    IsFreeTower (fun _ => ordinaryGrid φ L) κ₀ C₀ ∧
  ∃ (T : ℕ → DriftSeries d Lattice) (e : ℕ → ℝ) (h₁ Cinc ρ : ℝ),
    0 < h₁ ∧ (∀ m, 0 < e m) ∧ 0 < Cinc ∧ 0 < ρ ∧ ρ < 1 ∧
  ∀ Cmin : ℝ,
  ∃ (M : ℕ → ℝ) (M' p CL Cc ac hNoise kpen ζ τ₀ : ℝ),
    (∀ m, 0 < M m) ∧ 0 < M' ∧ 0 < p ∧ 0 < CL ∧ Cmin ≤ CL ∧ 0 < Cc ∧ 0 < ac ∧
    0 < hNoise ∧ 0 < kpen ∧ 0 < ζ ∧ ζ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ Tmax : ℝ, 0 < Tmax →
  ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ τ/100 ∧
  ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
  ∀ (meshMin : ℝ → ℕ) (pathChord : ℝ → ℝ),
    (∀ a₂ > 8, 3*a₂ ≤ pathChord a₂) →
  ∃ (t₀ : Tests) (a₂ : ℝ) (cut : PassProfile 1 2) (S : ℝ),
    t₀.Valid ∧ t₀.τ = τ ∧ t₀.σ = σ ∧ t₀.h = hNoise ∧
    t₀.kpen = kpen ∧ t₀.ζ = ζ ∧ t₀.T ≤ Tmax ∧ 8 < a₂ ∧ a₂Min ≤ a₂ ∧
    meshMin a₂ ≤ t₀.mesh ∧ 0 < S ∧
    Real.sqrt t₀.δ ≤ τ^3 ∧ Real.sqrt (kpen*t₀.δ) ≤ σ/8 ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ t₀.δ →
    let t := {t₀ with δ := δ}
    ∃ (j s₀ radius : ℕ) (Ader : ℕ → ℝ),
      (∀ m, 0 < Ader m) ∧ L^2 ≤ s₀ ∧ 1000*(j+L+2) ≤ s₀ ∧
      (s₀ : ℝ) ≤ S*(1+|Real.log δ|) ∧
    ∃ (Cmove : ℝ) (Pmove : ℕ) (cDrop cPath : ℝ),
      1 ≤ Cmove ∧ 0 < cDrop ∧ 0 < cPath ∧
    ∀ a : ℝ, 0 < a → ∀ C₁ : ℝ,
      Q d
        { φ := φ, F := F, κ₀ := κ₀, h := h, CL := CL, csp := csp, η := η, α := α, A := A,
          E := E, cK := cK, M := M, M' := M', p := p, c := c, B := B, aPred := aPred,
          Cc := Cc, ac := ac, C₁ := C₁, cρ := 1, ρ := ρ, ε := ε, t := t, a₂ := a₂,
          a₃ := pathChord a₂, cut := cut, j := j, s₀ := s₀, radius := radius, Ader := Ader,
          Cmove := Cmove, Pmove := Pmove, cDrop := cDrop, cPath := cPath,
          L := L, a := a, h₁ := h₁, T := T, e := e } Cinc ρ

theorem ForClockRules.mono {Q Q' : (d : ℕ) → ClockRules d → ℝ → ℝ → Prop}
    (h : ∀ d, 2 ≤ d → ∀ (r : ClockRules d) Cinc ρ, 0 < r.a → 0 < Cinc → 0 < ρ → ρ < 1 →
      Q d r Cinc ρ → Q' d r Cinc ρ)
    (H : ForClockRules Q) : ForClockRules Q' := by
  intro d hd φ hφ a₂M
  obtain ⟨F, c, B, aP, h', cK, csp, η, α, A, E, ε, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, L₀, hL₀, H⟩ := H d hd φ hφ a₂M
  refine ⟨F, c, B, aP, h', cK, csp, η, α, A, E, ε, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, L₀, hL₀, fun L hL hLd hL8 => ?_⟩
  obtain ⟨κ₀, C₀, k1, k2, k3, T, e, h₁, Cinc, ρ, t1, t2, t3, t4, t5, H⟩ := H L hL hLd hL8
  refine ⟨κ₀, C₀, k1, k2, k3, T, e, h₁, Cinc, ρ, t1, t2, t3, t4, t5, fun Cmin => ?_⟩
  obtain ⟨M, M', p, CL, Cc, ac, hN, kp, ζ, τ₀, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12,
    m13, H⟩ := H Cmin
  refine ⟨M, M', p, CL, Cc, ac, hN, kp, ζ, τ₀, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12,
    m13, fun τ hτ hτ' Tm hTm => ?_⟩
  obtain ⟨σ₀, s1, s2, H⟩ := H τ hτ hτ' Tm hTm
  refine ⟨σ₀, s1, s2, fun σ hσ hσ' mM pC hpC => ?_⟩
  obtain ⟨t₀, a₂, cut, S, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, H⟩ :=
    H σ hσ hσ' mM pC hpC
  refine ⟨t₀, a₂, cut, S, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13,
    fun δ hδ hδ' => ?_⟩
  obtain ⟨j, s₀, ra, Ad, v1, v2, v3, v4, Cm, Pm, cD, cP, w1, w2, w3, H⟩ := H δ hδ hδ'
  exact ⟨j, s₀, ra, Ad, v1, v2, v3, v4, Cm, Pm, cD, cP, w1, w2, w3, fun a ha C₁ =>
    h d hd _ _ _ ha t3 t4 t5 (H a ha C₁)⟩

end
end SigmaModel.Stiff
