module

public import SigmaModel.Defs.Del.History
public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Defs.Stiff.Chain

/-!
# x.del.diskCost, x.del.combinedCost, x.del.insertionCost (P2:L3681–3739, L3908, L4388–4393)
Fixed clock, energy and move parameters of CompactStiffness; only actual
paired-grid chain data and its pointwise reverse kernels enter the costs.
-/

@[expose] public section

namespace SigmaModel.Del

open Compact Hist Stiff Grad MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

noncomputable section

/-- The constants already fixed by t.grad.scales, before H and the test.
The rates u₀ and cDel are the common rates in t.grad.project. -/
structure Rules (n L : ℕ) where
  φ : ℝ → ℝ
  t : Tests
  a₂ : ℝ
  cut : PassProfile 1 2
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
  power : ℝ
  s₀ : ℕ
  C₁ : ℝ
  cρ : ℝ
  ρ : ℝ
  c : ℝ
  B : ℝ
  aPred : ℝ
  Cc : ℝ
  ac : ℝ
  j : ℕ
  Ader : ℕ → ℝ
  Cmove : ℝ
  Pmove : ℕ
  cDrop : ℝ
  cPath : ℝ
  Kvel : ℝ
  metricBound : ℝ
  moveRadius : ℕ
  pathSpeed : ℝ
  Cpred : ℝ
  Cquad : ℝ
  τzero : ℝ
  Ch : ℝ
  ch : ℝ
  vh : ℝ
  Ctail : ℝ
  ctail : ℝ
  atail : ℝ

def Rules.schedule {n L : ℕ} (r : Rules n L) (H β : ℝ) (R : ℕ) : Schedule :=
  ⟨n,L,H,β,r.C₁+2,R,r.t.mesh⟩

def Rules.Valid {n L : ℕ} (r : Rules n L) : Prop :=
  3 ≤ n ∧ 10 ≤ L ∧ IsDyadic L ∧ IsBump r.φ ∧ r.t.Valid ∧
  0 < r.h ∧ 0 < r.CL ∧ 0 < r.csp ∧ 0 < r.η ∧ 0 < r.α ∧
  0 < r.A ∧ 0 < r.E ∧ 0 < r.cK ∧ (∀ m, 0 < r.M m) ∧
  0 < r.M' ∧ 0 < r.power ∧ 0 < r.C₁ ∧ 0 < r.cρ ∧ 0 < r.ρ ∧ r.ρ < 1 ∧
  0 < r.c ∧ 0 < r.B ∧ 0 < r.aPred ∧ 0 < r.Cc ∧ 0 < r.ac ∧
  (∀ m, 0 < r.Ader m) ∧ 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath ∧
  1 ≤ r.Kvel ∧ 1 ≤ r.metricBound ∧ 0 < r.pathSpeed ∧
  0 < r.Ch ∧ 0 < r.ch ∧ 0 < r.vh ∧ 0 < r.Ctail ∧ 0 < r.ctail ∧ 0 < r.atail ∧
  1 ≤ r.Cpred ∧ 1 ≤ r.Cquad ∧ 0 < r.τzero ∧ r.τzero < r.t.τ/8 ∧
  8*r.t.T ≤ r.τzero^Compact.p ∧
  r.Cpred / L < (L : ℝ)^(-(9/10 : ℝ))/3 ∧
  r.Cpred / (L : ℝ)^2 < (L : ℝ)^(-(9/5 : ℝ))/2 ∧
  r.Cquad*r.τzero*(L : ℝ)^(9/10 : ℝ)+2*r.τzero ≤ 2/3 ∧
  8 < r.a₂ ∧ L^2 ≤ r.s₀ ∧ 1000*(r.j+L+2) ≤ r.s₀ ∧
  r.κ₀ 0 = laplaceForm ∧ (∀ i, IsForm r.F (r.κ₀ i)) ∧
  (∃ C₀ : ℕ → Lattice → Lattice → ℝ,
    IsFreeTower (fun _ => ordinaryGrid r.φ L) r.κ₀ C₀) ∧
  ∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u

/-- P2:L3685, L3719: a fixed moving disk and speed bound for each label.
The count and locality properties are those of the actual move family. -/
def StageGeometry {Rf Rb n : ℕ} [NeZero Rf] [NeZero Rb]
    {Y I : Type} [Fintype Y] [DecidableEq Y] [Fintype I] [LinearOrder I]
    (p : StepData (Site Rf Rf) Y (Site Rb Rb) I n) (radius : ℕ) (speed : ℝ) : Prop :=
  (∀ j, ∃ y : Site Rf Rf, ∀ x, p.block x ∈ (p.rules j).moving →
    siteDist y x ≤ radius) ∧
  (p.hasPaths = true → ∀ j mark z, (z,mark) ∈ (p.rules j).support →
    ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, ∀ x,
      dist (((p.rules j).path mark u z).1 x) (((p.rules j).path mark v z).1 x) ≤
        speed*|u-v|)

def Rules.ChainValid {n L : ℕ} (r : Rules n L) {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs) : Prop :=
  D.HistoryEquations r.φ r.t r.a₂ r.cut r.Cmove r.Pmove r.cDrop r.cPath ∧
  D.LevelBounds r.t r.F r.κ₀ r.h r.CL r.csp r.η r.α r.A r.E r.cK
    r.M r.M' r.power r.s₀ ∧
  D.ObservationBounds r.φ r.t r.c r.B r.aPred r.csp r.Cc r.ac r.j r.Ader ∧
  D.ClockBounds r.CL r.C₁ r.cρ r.ρ ∧
  (∀ ref i, letI := (r.schedule H β R).levelNeZero hs ref i
    CutoffGuards (R := (r.schedule H β R).sideAt ref i) (n := n) r.t ∧
    100*r.s₀ ≤ (r.schedule H β R).sideAt ref i) ∧
  (∀ (i : Fin ((r.schedule H β R).J+1)),
    letI := (r.schedule H β R).levelNeZero hs false i
    ∀ q : Config ((r.schedule H β R).LevelSite false i) n, q ∈ chart r.t.τ →
    ∀ v, Tangent q v →
      let W := Grad.irregularWeights (r.schedule H β R) hs r.φ D.b
        (D.incoming false) (D.incoming true) i
      countSq v/2 ≤ metric r.Kvel W q v ∧ metric r.Kvel W q v ≤ r.metricBound*countSq v) ∧
  (∀ i : Fin (r.schedule H β R).J,
    letI := (D.steps false i).order
    let p := (D.steps false i).data
    StageGeometry p r.moveRadius r.pathSpeed ∧
      Hist.Incoming p r.Cmove r.Pmove r.α r.s₀ ∧
    let g := (r.schedule H β R).grid hs false i
    let I := D.incoming false i
    (∀ Y x, |g.Q r.φ Y x| ≤ r.Cpred/(L : ℝ)^2) ∧
    (∀ Y : g.Y, ∑ Z : g.Y,
      |D.K false i.succ Y Z - (if Y = Z then 1 else 0) +
        (g.Q r.φ * g.P r.φ I.K) Y Z| ≤ r.Cquad / D.b i.val) ∧
    (∀ V : Config g.Y n, ∀ dv : ℝ, 0 ≤ dv →
      (∀ e : Bond g.coarse, chord V e ≤ dv) →
      ∀ e : Bond g.fine,
        ‖g.predict r.φ I.K V e.1 - g.predict r.φ I.K V e.tip‖ ≤ r.Cpred/L*dv) ∧
    (∀ Sstar, g.MinimumFamily r.φ (D.b i.val) r.t.τ I Sstar →
      g.CentreJetBound (4*r.t.τ) r.Cquad r.ac Sstar 1 ∧
      (∀ V ∈ chart (4*r.t.τ), ∀ dv : ℝ, 0 ≤ dv →
        (∀ e : Bond g.coarse, chord V e ≤ dv) →
        ∀ x, ‖(Sstar V x : Amb (r.schedule H β R).n)-g.predict r.φ I.K V x‖ ≤ r.Cquad/2*dv^2) ∧
      ∀ V ∈ chart (4*r.t.τ), ∀ V' ∈ chart (4*r.t.τ),
        ∀ A : Finset g.Y, A.Nonempty → (∀ Y ∉ A, V Y = V' Y) →
        ∀ x, dist (Sstar V x) (Sstar V' x) ≤
          r.Cquad*Real.exp (-r.ac*Hist.setDistance {g.index x} A))) ∧
  (letI : NeZero ((r.schedule H β R).sideAt false 0) :=
      (r.schedule H β R).levelNeZero hs false 0
   letI := (r.schedule H β R).levelNeZero hs false 0
   letI := (D.initial false).order
   let p := (D.initial false).data
   StageGeometry p r.moveRadius r.pathSpeed ∧ Hist.Incoming p r.Cmove r.Pmove r.α r.s₀) ∧
  (letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
   letI := (D.terminal false).order
   let p := (D.terminal false).data
   StageGeometry p r.moveRadius r.pathSpeed ∧ Hist.Incoming p r.Cmove r.Pmove r.α r.s₀)

variable {s : Schedule} {hs : s.Valid}

/-- The reverse law of the fine spins at step `i` given the output `V`: draw from the normalised
reverse joint density, then undo the history. P2:L933, L1811–1815. -/
def reverseLaw (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests) (i : Fin s.J)
    (V : Config (s.grid hs false i).Y s.n) :
    Measure (Config (s.grid hs false i).X s.n) :=
  letI := (D.steps false i).order
  let p := (D.steps false i).data
  let g := s.grid hs false i
  (g.reverseJoint φ t (D.b i.val) ((D.laws false).U i.castSucc)
    ((D.laws false).centres i) (p.weights ∅) V).map
      (fun z => (Collection.undo z.2 z.1).1)

/-- Only the identities on the enlarged chart are needed, since projection
derivatives are evaluated there. -/
def ReverseIdentities (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests)
    (K : ReverseKernels s hs false) : Prop :=
  IsMarkovKernel K.initial ∧ (∀ i, IsMarkovKernel (K.steps i)) ∧
  IsMarkovKernel K.terminal ∧
  (letI := s.levelNeZero hs false (Fin.last s.J)
   letI := (D.terminal false).order
   ∀ q ∈ chart t.τ, K.terminal q =
     ((D.terminal false).data.weights ∅).reverse (spinState q)) ∧
  (letI : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
   letI := (D.initial false).order
   letI := s.levelNeZero hs false 0
   ∀ q ∈ chart t.τ, K.initial q =
    ((D.initial false).data.weights ∅).reverse (spinState q)) ∧
  ∀ i V, V ∈ chart t.τ → K.steps i V = reverseLaw D φ t i V

def projected (K : ReverseKernels s hs false)
    (f : Config (s.LevelSite false 0) s.n → ℂ)
    (i : Fin (s.J+1)) (q : Config (s.LevelSite false i) s.n) : ℂ :=
  (K.test (fun x => (f x).re) i q : ℂ) +
    Complex.I * (K.test (fun x => (f x).im) i q : ℂ)

def Pcost (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests) (Kvel : ℝ)
    (K : ReverseKernels s hs false) (f : Config (s.LevelSite false 0) s.n → ℂ)
    (i : Fin (s.J+1)) : ℝ :=
  letI := s.levelNeZero hs false i
  Grad.gradientCost t (D.b i.val) Kvel ((D.laws false).U i)
    (Grad.irregularWeights s hs φ D.b (D.incoming false) (D.incoming true) i)
    (projected K f i)

def Rcost (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests)
    (K : ReverseKernels s hs false) (f : Config (s.LevelSite false 0) s.n → ℂ)
    (u : ℝ) (i : Fin s.J) : ℝ :=
  letI := (D.steps false i).order
  letI : NeZero (s.sideAt false i.succ) := s.levelNeZero hs false i.succ
  let p := (D.steps false i).data
  let g := s.grid hs false i
  Grad.removalCost t (D.b (i.val+1 : ℕ)) ((D.laws false).U i.succ)
    (fun o V => ∫ q, Grad.historyRemoval p u o (projected K f i.castSucc) (q,V)
      ∂g.conditionalFine φ t (D.b i.val) ((D.laws false).U i.castSucc)
        ((D.laws false).centres i) (p.Z ∅) V)

def Ucost (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests) (Kvel u c : ℝ)
    (K : ReverseKernels s hs false) (f : Config (s.LevelSite false 0) s.n → ℂ)
    (i : Fin s.J) : ℝ :=
  Pcost D φ t Kvel K f i.castSucc + Real.exp (-c*D.b i.val) * Rcost D φ t K f u i

def Qcost (D : Chain s hs) (t : Tests) (r : ℕ)
    (K : ReverseKernels s hs false) (f : Config (s.LevelSite false 0) s.n → ℂ)
    (i : Fin (s.J+1)) : ℝ≥0∞ :=
  letI := s.levelNeZero hs false i
  diskCost (levelOmission (D.laws false) t D.b i) (projected K f i) r

def Ecost (hs : s.Valid) (f : Config (s.LevelSite false 0) s.n → ℂ) : ℝ :=
  letI := s.levelNeZero hs false 0
  Grad.microscopicEnergy s.β f

def Jcost {nL : ℕ} {r : Rules 3 nL} {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs)
    (ψ : ℝ → ℝ) (ratio scale : ℝ) (frame : Sph 3 → Sph 3)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
    (i : Fin ((r.schedule H β R).J+1)) : ℝ≥0∞ :=
  letI := (r.schedule H β R).levelNeZero hs false i
  insertionCostOn ψ ratio scale frame (baseSite ratio scale)
    ((D.laws false).LevelLaw r.t D.b i) (projected K f i) Finset.univ

/-- The two biases at one centre o of the grid above l, integrated against the worst
omission there. For the witness of the conditional data of the step, the integrand is
`DelReverseCost`. P2:L3731–3739, L4524–4528. -/
def reverseBias {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs) (u c : ℝ)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
    (l : Fin (r.schedule H β R).J) (o : (r.schedule H β R).LevelSite false l.succ) : ℝ≥0∞ :=
  letI := (D.steps false l).order
  let p := (D.steps false l).data
  let g := (r.schedule H β R).grid hs false l
  let F : Config g.X 3 → ℂ := projected K f l.castSucc
  let res := fun V => g.conditionalFine r.φ r.t (D.b l.val) ((D.laws false).U l.castSucc)
    ((D.laws false).centres l) ((D.laws false).Zstep l) V
  ⨆ E : Finset ((r.schedule H β R).LevelSite false l.succ),
    ∫⁻ V, ENNReal.ofReal
      ((∫ q, ∫ γ, ∑ x, Real.exp (-u*siteDist (t := g.coarse) (w := g.coarse) o (g.index x)) *
          complexSiteSq (X := g.X) F (Collection.undo γ (q,V)).1 x ∂p.π ∅ (q,V) ∂res V) +
        Real.exp (-c*D.b l.val) *
          ∫ q, historyRemoval p u (some o) F (q,V) ∂res V)
      ∂levelOmission (D.laws false) r.t D.b l.succ E

end
end SigmaModel.Del
