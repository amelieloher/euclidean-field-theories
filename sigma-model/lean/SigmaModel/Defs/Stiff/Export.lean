module

public import SigmaModel.Defs.Stiff.Chain
public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Defs.Hist.Match
public import SigmaModel.Defs.Hist.Symmetry

/-!
# t.grad.scales: what the later sections take from the chain

P2:L2945–2971 (the theorem), and the facts on the same chain used at P2:L1465–1469, L1864,
L1968–1980, L2594–2605, L2993, L3685, L3719, L4546–4582, L5819–5834. The clock theorem asserts
the existence of one chain, so every property a later section needs is part of `Chain.Exports`.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred
open scoped ENNReal Matrix

namespace SigmaModel.Stiff

noncomputable section

/-- One stage of a chain: the hypotheses of the history estimates with the same constants
(C, P) as `RuleProperties` and `RuleSmooth`, as `HistoryBirthRates` and the other users ask.
`RuleProperties` is not monotone in C because of `cap`, so the constants of the incoming
bounds are chosen first and the step data are built for every C, P above a threshold which
contains them. Also a fixed moving radius, rotation equivariance, and the path maps of the flow stages.
P2:L1968–1980, L2440–2463, L3685, L3719. -/
structure StageInputs {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (d : Hist.StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) (rate : ℝ) (sStar radius : ℕ)
    (paths : Bool) : Prop where
  /-- p.cpt.history hypotheses e.hist.data–e.hist.mixed. P2:L1968–1980. -/
  incoming : Hist.Incoming d C P rate sStar
  /-- Every move changes a disk of fixed radius. P2:L3685. -/
  radius : ∀ j, (d.rules j).moving ⊆ ball (d.rules j).centre radius
  /-- O(n) equivariance of the marked rules. P2:L1769. -/
  rotation : ∀ j, (d.rules j).RotationEquivariant
  /-- Path maps at the first stage and at n ≥ 4. P2:L1522–1526, L3719. -/
  pathMaps : paths = true → ∀ j, (d.rules j).PathMaps C

variable {s : Schedule} {hs : s.Valid}

/-- `StageInputs` at the first stage, every observation and the terminal stage of both
chains. -/
def Chain.HistoryInputs (D : Chain s hs) (C : ℝ) (P : ℕ) (rate : ℝ) (sStar radius : ℕ) :
    Prop :=
  ∀ ref,
    (letI : NeZero (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ)) := s.levelNeZero hs ref 0
     letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
     letI : LinearOrder (InitialLabel (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ))) :=
       (D.initial ref).order
     letI : LinearOrder (InitialLabel (s.sideAt ref 0)) := (D.initial ref).order
     StageInputs (D.initial ref).data C P rate sStar radius true) ∧
    (∀ i : Fin s.J,
      letI := (D.steps ref i).order
      StageInputs (D.steps ref i).data C P rate sStar radius (decide (4 ≤ s.n))) ∧
    (letI : NeZero (s.sideAt ref ((Fin.last s.J : Fin (s.J+1)) : ℕ)) :=
       s.levelNeZero hs ref (Fin.last s.J)
     letI : LinearOrder (Bond (s.sideAt ref ((Fin.last s.J : Fin (s.J+1)) : ℕ))) :=
       (D.terminal ref).order
     StageInputs (D.terminal ref).data C P rate sStar radius (decide (4 ≤ s.n)))

/-- The matrix entries of the Schur error on both grids: the second bound of the display in
p.grad.regular. P2:L2600. -/
def Chain.SchurError (D : Chain s hs) (φ : ℝ → ℝ) (CL rate : ℝ) : Prop :=
  ∀ ref (i : Fin s.J) (Y Z : (s.grid hs ref i).Y),
    |s.trialRatio D.b i * D.K ref i.succ Y Z -
      GridSchur (s.grid hs ref i) φ (D.K ref i.castSucc) Y Z| ≤
        CL / D.b i.val * Real.exp (-rate * siteDist Y Z)

/-- Sides and terminal chords at every level. Fields up to chord `a₃ / mesh` lie in the chart of
radius τ/8 and have small cutoff energy. P2:L1465–1469, L4606, L5819–5834. -/
def TerminalGuard (s : Schedule) (hs : s.Valid) (t : Tests) (a₃ : ℝ) (s₀ : ℕ) : Prop :=
  2 ≤ t.mesh ∧
  ∀ ref (i : Fin (s.J+1)), letI := s.levelNeZero hs ref i
    2000 * (10 * t.mesh + s₀ + 1) < s.sideAt ref i ∧
    ∀ q : Config (Site (s.sideAt ref i) (s.sideAt ref i)) s.n,
      (∀ e : Bond (s.sideAt ref i), chord q e ≤ a₃ / t.mesh) →
      q ∈ chart (t.τ / 8) ∧ Ecut t.rate q < t.T / 2

/-- The terminal partition matches on the whole comparison neighbourhood, including the
exceptional interval. P2:L1463, L5821–5823. -/
def Chain.terminalAligned {R R' : ℕ} [NeZero R] [NeZero R']
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
    (K : ℕ) (m : Compact.Match A A' l) : Prop :=
  ∀ x : Compact.neighbourhood A l,
    (x.val.1.val ∈ terminalAxis K R ↔ (m.equiv x).val.1.val ∈ terminalAxis K R') ∧
    (x.val.2.val ∈ terminalAxis K R ↔ (m.equiv x).val.2.val ∈ terminalAxis K R')

/-- The terminal rules of the two grids come from one local construction: reference
translations by whole terminal intervals, and matched rules on aligned matches.
P2:L1769, L5821–5823. -/
def Chain.TerminalMatched (D : Chain s hs) (t : Tests) (C : ℝ) (P s₀ : ℕ) : Prop :=
  letI := s.levelNeZero hs false (Fin.last s.J)
  letI := s.levelNeZero hs true (Fin.last s.J)
  letI := (D.terminal false).order
  letI := (D.terminal true).order
  let d := (D.terminal false).data
  let d' := (D.terminal true).data
  (∀ a : s.LevelSite true (Fin.last s.J),
    a.1.val % t.mesh = 0 → a.2.val % t.mesh = 0 →
    ∃ S : Hist.StepSymmetry d', S.Valid d' ∧ ∀ x, S.fine x = x + a) ∧
  ∀ (A : Finset (s.LevelSite false (Fin.last s.J)))
    (A' : Finset (s.LevelSite true (Fin.last s.J))) (l : ℕ),
    A.Nonempty → 10 * (Nat.ceil (Hist.logarithmic C P (D.b s.J)) + s₀ + 1) ≤ l →
    ∀ m : Compact.Match A A' l, m.sameGrid = false → Chain.terminalAligned t.mesh m →
      ∃ p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m,
        Nonempty (Hist.MatchedRules d d' p)

/-- Rotation equivariance of all rules and the translations of the reference rules, with wrap.
P2:L1769, L1864, L2993, L5016–5018. -/
def Chain.Symmetries (D : Chain s hs) : Prop :=
  (∀ ref j, ((D.initial ref).data.rules j).RotationEquivariant) ∧
  (∀ ref i j, ((D.steps ref i).data.rules j).RotationEquivariant) ∧
  (∀ ref j, ((D.terminal ref).data.rules j).RotationEquivariant) ∧
  (letI := s.levelNeZero hs true (0 : Fin (s.J+1))
   letI : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
   letI := (D.initial true).order
   let d := (D.initial true).data
   ∀ a : s.LevelSite true 0,
     ∃ S : Hist.StepSymmetry d, S.Valid d ∧ ∀ x, S.fine x = x + a) ∧
  ∀ i : Fin s.J, letI := (D.steps true i).order
    let d := (D.steps true i).data
    ∀ a : (s.grid hs true i).Y,
      ∃ S : Hist.StepSymmetry d, S.Valid d ∧
        (∀ y, S.observation y = y + a) ∧
        (∀ x, S.fine x = x + (((s.L * a.1.val : ℕ) : ZMod (s.grid hs true i).fine),
          ((s.L * a.2.val : ℕ) : ZMod (s.grid hs true i).fine)))

/-- Terminal rules at every level with the constants of the chain; at the last level they are
the terminal rules of the chain. P2:L4573–4582. -/
def Chain.Appended (D : Chain s hs) (t : Tests) (a₂ : ℝ) (cut : PassProfile 1 2)
    (C : ℝ) (P : ℕ) (c₀ cPath rate : ℝ) (sStar radius : ℕ) : Prop :=
  ∀ ref, ∃ A : ∀ i : Fin (s.J+1), MarkedStage (s.LevelSite ref i) Empty (s.LevelSite ref i)
      (Bond (s.sideAt ref i)) s.n,
    A (Fin.last s.J) = D.terminal ref ∧
    ∀ i : Fin (s.J+1), letI := s.levelNeZero hs ref i
      letI := (A i).order
      let d := (A i).data
      Hist.RuleProperties d C P c₀ cPath ∧ Hist.RuleSmooth d C P ∧
      StageInputs d C P rate sStar radius (decide (4 ≤ s.n)) ∧
      Hist.TerminalStep d t ((D.laws ref).U i) a₂ cut ∧ d.b = D.b i.val

/-- The constants of t.grad.scales which the chain refers to. The side L and the fixed factor a
of the period are in the `Schedule`. The order of choice is that of `CompactStiffness.Stmt`. -/
structure ClockData where
  /-- The bump of the block average. P2:L2947. -/
  φ : ℝ → ℝ
  /-- The class of free forms of Paper 1. -/
  F : FormClass
  /-- The free tower of plane kernels. P2:L2982. -/
  κ₀ : ℕ → Lattice → ℝ
  /-- Width of the reference symbol, below F.rate/4. P2:L2345. -/
  h : ℝ
  /-- The constant C_L of the reference bound and of the Schur error. P2:L2330–2332, L2600,
  L3007–3013. -/
  CL : ℝ
  /-- Spatial rate of the incoming kernel. P2:L2345. -/
  csp : ℝ
  /-- Rate of matched increments. P2:L2346. -/
  η : ℝ
  /-- Rate of the strip bound; it is also the history rate on the chain. P2:L2346, L2461. -/
  α : ℝ
  /-- Amplitude of the broad strip. P2:L2335–2336, L2347. -/
  A : ℝ
  /-- Amplitude of the narrow strip. P2:L2335–2336, L2347. -/
  E : ℝ
  /-- Entry rate in the strip bound. P2:L2345. -/
  cK : ℝ
  /-- Regularity bounds of orders four to eight. P2:L2317–2323, L2348. -/
  M : ℕ → ℝ
  /-- Agreement constant of the energy. P2:L2317–2323, L2348. -/
  M' : ℝ
  /-- Power of the strength at order eight. P2:L2317–2323, L2348. -/
  p : ℝ
  /-- Ellipticity of the incoming precision. P2:L2363–2378, L2405–2408. -/
  c : ℝ
  /-- Moment and prediction constant. P2:L2363–2378, L2405–2408. -/
  B : ℝ
  /-- Decay rate of the precision and of the prediction. P2:L2363–2378, L2405–2408. -/
  aPred : ℝ
  /-- Constant of the centre estimates. P2:L1029–1053. -/
  Cc : ℝ
  /-- Rate of the centre estimates. P2:L1029–1053. -/
  ac : ℝ
  /-- Summation constant C₁(L); the buffer is D₀ = C₁+2. P2:L3044–3058. -/
  C₁ : ℝ
  /-- Exponent of the period error in the increment of the strength. P2:L2962. -/
  cρ : ℝ
  /-- Geometric factor of the history error in the increment. P2:L2962. -/
  ρ : ℝ
  /-- Smallness of the sparse defect at n = 3. P2:L961–966. -/
  ε : ℝ
  /-- The tests, including τ, σ, T, the mesh and δ. P2:L2345–2350. -/
  t : Tests
  /-- Terminal chord level a₂. P2:L1465–1469. -/
  a₂ : ℝ
  /-- Chord level a₃ for which the terminal guard holds. P2:L1466. -/
  a₃ : ℝ
  /-- Terminal cutoff profile. -/
  cut : PassProfile 1 2
  /-- Number of iterations of the centres. P2:L1029–1053. -/
  j : ℕ
  /-- Matching margin, logarithmic in δ. P2:L2349. -/
  s₀ : ℕ
  /-- Fixed radius of the moving sets. P2:L3685. -/
  radius : ℕ
  /-- Derivative bounds of the centres. P2:L1029–1053. -/
  Ader : ℕ → ℝ
  /-- Move constant, common to all stages and to the history bounds. P2:L1968–1980. -/
  Cmove : ℝ
  /-- Move power, common to all stages. -/
  Pmove : ℕ
  /-- Energy drop of a move. -/
  cDrop : ℝ
  /-- Energy drop along a path. -/
  cPath : ℝ

/-- Everything the chain satisfies apart from the clock bounds, which follow from the increments
of the strengths. P2:L2947–2971 and the uses named at each field. -/
structure Chain.Complete (D : Chain s hs) (r : ClockData) : Prop where
  /-- The laws are those of the actual weights of both compact chains. P2:L1804–1815. -/
  equations : D.HistoryEquations r.φ r.t r.a₂ r.cut r.Cmove r.Pmove r.cDrop r.cPath
  /-- History bounds, moving radius, equivariance and path maps at every stage, at the rate α,
  the margin s₀ and the constants of the moves. P2:L1968–1980, L2440–2463, L3685, L3719. -/
  inputs : D.HistoryInputs r.Cmove r.Pmove r.α r.s₀ r.radius
  /-- e.clk.reg, e.clk.inc, e.clk.strip and the reference bound at every level.
  P2:L2317–2336, L2952–2953. -/
  levels : D.LevelBounds r.t r.F r.κ₀ r.h r.CL r.csp r.η r.α r.A r.E r.cK r.M r.M' r.p r.s₀
  /-- The Schur error entry by entry on both grids. P2:L2600. -/
  schur : D.SchurError r.φ r.CL r.csp
  /-- Precision, prediction and centres at every observation. P2:L1029–1053, L2363–2378,
  L2405–2408. -/
  observations : D.ObservationBounds r.φ r.t r.c r.B r.aPred r.csp r.Cc r.ac r.j r.Ader
  /-- Cutoff guards, quadratic bounds and large sides at every level. -/
  guards : ∀ ref (i : Fin (s.J+1)), letI := s.levelNeZero hs ref i
    Hist.CutoffGuards (R := s.sideAt ref i) (n := s.n) r.t ∧
    IsQuadratic r.c r.B r.csp (D.K ref i) ∧ 100 * r.s₀ ≤ s.sideAt ref i
  /-- The reserved bond penalty is positive from the chord ε on. Used by the omission bounds.
  P2:L1895–1914. -/
  reserved : ∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u
  /-- The terminal mesh and chords at every level. P2:L1465–1469. -/
  terminalGuard : TerminalGuard s hs r.t r.a₃ r.s₀
  /-- Symmetries of the rules and of the step data. P2:L1864, L2993. -/
  symmetries : D.Symmetries
  /-- Matched terminal rules of the two grids. P2:L5821–5823. -/
  matched : D.TerminalMatched r.t r.Cmove r.Pmove r.s₀
  /-- Terminal rules appended at every level. P2:L4573–4582. -/
  appended : D.Appended r.t r.a₂ r.cut r.Cmove r.Pmove r.cDrop r.cPath r.α r.s₀ r.radius
  /-- e.cpt.sparse on the actual grid. P2:L961–966. -/
  sparse : ∀ i : Fin (s.J+1), letI := s.levelNeZero hs false i
    SparseDefect r.ε r.csp (D.K false i)
      (planeFold (s.sideAt false i) (convKer (D.κ i)))
  /-- The level zero reference kernel is the plane Laplacian plus the shortest lift of the
  history correction. P2:L2993. -/
  lift : ∀ x y : Lattice, D.κ 0 (y - x) = convKer laplaceForm x y +
    shortestLift (s.sideAt true ((0 : Fin (s.J+1)) : ℕ))
      (fun u v => D.K true 0 u v -
        planeFold (s.sideAt true 0) (convKer laplaceForm) u v) x y

/-- What `CompactStiffness.Stmt` exports about its chain. -/
structure Chain.Exports (D : Chain s hs) (r : ClockData) : Prop extends D.Complete r where
  /-- The reference forms are those of the free tower of Paper 1, starting at the plane
  Laplacian. Used for the recorded and tilted laws. P2:L2980, L2993, L4546. -/
  freeTower : r.κ₀ 0 = laplaceForm ∧ (∀ i, IsForm r.F (r.κ₀ i)) ∧
    ∃ C₀ : ℕ → Lattice → Lattice → ℝ,
      IsFreeTower (fun _ => ordinaryGrid r.φ s.L) r.κ₀ C₀
  /-- The strengths: ratios, buffer, lower bound H, increments, comparison with H+J-i and the
  exit value. P2:L2958–2971. -/
  clock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ

end
end SigmaModel.Stiff
