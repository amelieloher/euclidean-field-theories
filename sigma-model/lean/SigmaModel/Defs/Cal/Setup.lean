module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Statements.Stiff.Clock
public import SigmaModel.Defs.Obs.Free
public import SigmaModel.Defs.Obs.Grid

/-!
# Fixed input data of Section 9, P2:L4546–4559,L4654,L4828–4836
The compact side, clock, histories and predictions are those of Section 6.
Their bounds are reused as predicates on Stiff.Chain, and the symmetries and
incoming history bounds are those exported with the chain by the clock.
The order of the constants is that of P2:L980–988.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace SigmaModel.Cal

open Compact Stiff SigmaModel.Pred

noncomputable section

structure RuleCore where
  n : ℕ
  L : ℕ
  φ : ℝ → ℝ
  F : FormClass
  κ₀ : ℕ → Lattice → ℝ
  h : ℝ
  CL : ℝ
  csp : ℝ
  η : ℝ
  α : ℝ
  A : ℝ
  E : ℝ
  cK : ℝ
  M : ℕ → ℝ
  M' : ℝ
  p : ℝ
  c : ℝ
  B : ℝ
  aPred : ℝ
  Cc : ℝ
  ac : ℝ
  C₁ : ℝ
  cρ : ℝ
  ρ : ℝ

structure Rules extends RuleCore where
  t : Tests
  a₂ : ℝ
  cut : PassProfile 1 2
  a : ℝ
  j : ℕ
  s₀ : ℕ
  Ader : ℕ → ℝ
  Cmove : ℝ
  Pmove : ℕ
  cDrop : ℝ
  cPath : ℝ

def Rules.Valid (r : Rules) : Prop :=
  3 ≤ r.n ∧ 10 ≤ r.L ∧ IsDyadic r.L ∧ IsBump r.φ ∧ r.t.Valid ∧
  8 ≤ r.L * min r.cK (min r.csp r.η) ∧ r.L^2 ≤ r.s₀ ∧
  (∀ m, 0 < r.M m) ∧ 0 < r.M' ∧ 0 < r.p ∧
  0 < r.a ∧ 8 < r.a₂ ∧ 2 ≤ r.t.mesh ∧
  0 < r.h ∧ 0 < r.CL ∧ 0 < r.csp ∧ 0 < r.η ∧ 0 < r.α ∧
  0 < r.A ∧ 0 < r.E ∧ 0 < r.cK ∧ 8*r.csp < r.cK ∧
  0 < r.c ∧ 0 < r.B ∧ 0 < r.aPred ∧ 0 < r.Cc ∧ 0 < r.ac ∧
  0 < r.C₁ ∧ 0 < r.cρ ∧ 0 < r.ρ ∧ r.ρ < 1 ∧
  1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath ∧
  r.κ₀ 0 = laplaceForm ∧ (∀ i, IsForm r.F (r.κ₀ i)) ∧
  (∃ C₀ : ℕ → Lattice → Lattice → ℝ,
    IsFreeTower (fun _ => ordinaryGrid r.φ r.L) r.κ₀ C₀) ∧
  ∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u

/-- The constants of the core which are chosen before L: dimension, bump, class of free forms,
spatial rates, quadratic and strip bounds. P2:L984, L2340–2345. -/
def RuleCore.starred (k : RuleCore) :=
  (k.n, k.φ, k.F, k.h, k.csp, k.η, k.α, k.A, k.E, k.cK, k.c, k.B, k.aPred)

/-- The order of the constants of P2:L980–988. First the data of `RuleCore.starred` (the other
fields of `k` are not read), then a large dyadic L, then the rest of the core (tower, regularity,
centre and increment bounds), then the noise multiplier h and the residual multipliers k_pen, ζ
of the tests, then τ small, then σ small, then δ small; all other rules and all moments come
last. -/
def ForLargeRules (P : Rules → Prop) : Prop :=
  ∀ k : RuleCore, 3 ≤ k.n → IsBump k.φ → 0 < k.h → 0 < k.csp → 0 < k.η → 0 < k.α →
    0 < k.A → 0 < k.E → 0 < k.cK → 0 < k.c → 0 < k.B → 0 < k.aPred →
    8*k.csp < k.cK → k.cK < k.h/4 → k.α < k.cK/8 → k.α < k.η/100 →
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀, IsDyadic L →
    ∀ core : RuleCore, core.starred = k.starred → core.L = L →
    ∀ hNoise kpen ζ : ℝ, 0 < hNoise → 0 < kpen → 0 < ζ → ζ ≤ 1 →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ r : Rules, r.toRuleCore = core → r.Valid →
      r.t.h = hNoise → r.t.kpen = kpen → r.t.ζ = ζ → r.t.τ = τ → r.t.σ ≤ σ₀ →
      Real.sqrt r.t.δ ≤ τ^3 → Real.sqrt (r.t.kpen*r.t.δ) ≤ r.t.σ/8 → P r

variable {s : Schedule} {hs : s.Valid} {ref : Bool}

def Rules.MeshLegal (r : Rules) (s : Schedule) : Prop :=
  ∀ ref i, i ≤ s.J → 3 ≤ s.sideAt ref i / r.t.mesh

/-- The hypotheses on the chain. The symmetries are `Chain.Symmetries` and the incoming
history bounds e.hist.data–e.hist.mixed, at the constants (Cmove, Pmove) of the moves, are
`Chain.HistoryInputs`; both are exported by the clock. P2:L1769, L1968–1980, L2440–2463,
L4546–4559. -/
def Rules.ChainInput (r : Rules) (D : Chain s hs) : Prop :=
  s.n = r.n ∧ s.L = r.L ∧ s.mesh = r.t.mesh ∧ s.D₀ = r.C₁+2 ∧
  r.a * rBeta s.n s.β ≤ s.R ∧ r.MeshLegal s ∧
  D.HistoryEquations r.φ r.t r.a₂ r.cut r.Cmove r.Pmove r.cDrop r.cPath ∧
  D.LevelBounds r.t r.F r.κ₀ r.h r.CL r.csp r.η r.α r.A r.E r.cK r.M r.M' r.p r.s₀ ∧
  D.ObservationBounds r.φ r.t r.c r.B r.aPred r.csp r.Cc r.ac r.j r.Ader ∧
  D.ClockBounds r.CL r.C₁ r.cρ r.ρ ∧ D.Symmetries ∧
  (∀ ref (i : Fin (s.J+1)), letI := s.levelNeZero hs ref i
    Hist.CutoffGuards (R := s.sideAt ref i) (n := s.n) r.t ∧
    100*r.s₀ ≤ s.sideAt ref i ∧
    ∀ q : Level s ref i, (∀ e, chord q e ≤ 2*r.a₂/s.mesh) →
      Ecut r.t.rate q < r.t.T/2 ∧ q ∈ chart (r.t.τ/8)) ∧
  ∃ radius : ℕ, D.HistoryInputs r.Cmove r.Pmove r.α r.s₀ radius

/-- The appended terminal rules at every level, with their incoming history bounds at the
constants of the moves; the clock exports them as `Chain.Appended`. P2:L4573–4582. -/
def Rules.AppendInput (r : Rules) (D : Chain s hs) (A : Appendix s ref) : Prop :=
  A (Fin.last s.J) = D.terminal ref ∧
  ∀ i : Fin (s.J+1), letI := s.levelNeZero hs ref i
    letI := (A i).order
    let d := (A i).data
    Hist.RuleProperties d r.Cmove r.Pmove r.cDrop r.cPath ∧
    Hist.RuleSmooth d r.Cmove r.Pmove ∧ (∀ j, (d.rules j).RotationEquivariant) ∧
    Hist.TerminalStep d r.t ((D.laws ref).U i) r.a₂ r.cut ∧ d.b = D.b i.val ∧
    ∃ radius : ℕ, StageInputs d r.Cmove r.Pmove r.α r.s₀ radius (decide (4 ≤ s.n))

/-- Exact conditional joint laws for the appended observation, including the
separate draw at the terminal level (P2:L4573–4582). -/
def Reference.DrawEquations {D : Chain s hs} (E : Reference D ref)
    (r : Rules) : Prop :=
  ∀ i : Fin (s.J+1), letI := s.levelNeZero hs ref i
    letI := (E.appended i).order
    let d := (E.appended i).data
    let ν := (D.laws ref).LevelLaw r.t D.b i
    let μ := terminalLaw r.t d.b ((D.laws ref).U i) (E.appendZ i)
      (fun e q => terminalPass s.mesh 8 r.a₂ r.cut q e) ∅
    let J := (ν ⊗ₘ E.observe i).map
      (fun z => (z.1, output (K := s.mesh) E.samplers z.2))
    J = d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2,z.1.1)) ∧
    J.map Prod.snd = μ ∧
    J.map Prod.swap = μ ⊗ₘ E.appendReverse i

/-- The same posterior is used after the actual forward draw and after reweighting.
Every occurrence of the vertex product law has a finite, legal mesh. -/
def Reference.VertexEquations {D : Chain s hs} (E : Reference D ref) (r : Rules) : Prop :=
  ∀ i : Fin (s.J+1), ∀ [NeZero (s.sideAt ref i / s.mesh)],
    letI := s.levelNeZero hs ref i
    let ν := (D.laws ref).LevelLaw r.t D.b i
    let ρ := vertexLaw (K := s.mesh) E.samplers (E.W r.t i) r.a₂ r.cut
    let F := output (R := s.sideAt ref i) (K := s.mesh) E.samplers
    (E.observe i ∘ₘ ν) = ρ ∧
    (ρ.map F) ⊗ₘ E.vertexBack i = ρ.map (fun ω => (F ω,ω)) ∧
    (∀ q, E.vertexBack i q = Measure.pi fun y => E.vertexSite i y q) ∧
    (∀ V ∈ levelSupport D r.t ref i,
      E.observe i V = E.vertexBack i ∘ₘ ((E.observe i V).map F)) ∧
    ∀ y q q', outputAdmissible (K := s.mesh) r.a₂ q →
      outputAdmissible (K := s.mesh) r.a₂ q' →
      Set.EqOn q q' (incident (R := s.sideAt ref i) (K := s.mesh) y) →
      E.vertexSite i y q = E.vertexSite i y q'

def Reference.Valid {D : Chain s hs} (E : Reference D ref) (r : Rules) : Prop :=
  r.ChainInput D ∧ r.AppendInput D E.appended ∧
  (∃ cK : ℝ, 0 < cK ∧ E.samplers.PiecesValid s.mesh r.a₂ r.cut cK) ∧
  E.Markov ∧ E.ReverseEquations r.φ r.t r.a₂ r.cut ∧ E.LawEquations r.t ∧
  E.DrawEquations r ∧ E.VertexEquations r ∧
  (∀ i, (E.P.map (Run.v i)) (levelSupport D r.t ref i)ᶜ = 0) ∧
  (∀ i V, V ∈ outputSupport s ref i r.a₂ r.cut →
    E.appendReverse i V (levelSupport D r.t ref i)ᶜ = 0)

end
end SigmaModel.Cal


