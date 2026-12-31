module

public import SigmaModel.Defs.Compact.Energy
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# d.cpt.law (P2:L874–885, L907–941, L1783–1816, L1876–1890)

History weights are parameters until the history construction. The regular factor,
the compact/omitted laws and the reverse integrals are literal formulas.
The guards, including positivity away from cutoff support, are separate statements.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Compact

noncomputable section

structure Schedule where
  n : ℕ
  L : ℕ
  H : ℝ
  β : ℝ
  D₀ : ℝ
  R : ℕ
  mesh : ℕ

def Schedule.J (s : Schedule) : ℕ := top s.n s.L s.H s.β s.D₀

def Schedule.sideAt (s : Schedule) (ref : Bool) (i : ℕ) : ℕ :=
  if ref then referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J i
  else side s.L s.R i

def Schedule.Valid (s : Schedule) : Prop :=
  3 ≤ s.n ∧ 2 ≤ s.L ∧ IsDyadic s.L ∧ 0 < s.mesh ∧ 1 ≤ s.H ∧
  s.H ≤ s.β ∧ 0 ≤ s.D₀ ∧
  0 ≤ logLength s.n s.β - logLength s.n s.H - s.D₀ ∧
  (∀ ref i, i ≤ s.J → 3 ≤ s.sideAt ref i) ∧
  ∀ i < s.J, let R := s.sideAt false i
    let R' := s.sideAt false (i + 1)
    R - s.L * R' ≤ R'

def Schedule.grid (s : Schedule) (h : s.Valid) (ref : Bool) (i : Fin s.J) : Grid where
  L := s.L
  fine := s.sideAt ref i
  coarse := s.sideAt ref (i + 1)
  fine_pos := ⟨by have := h.2.2.2.2.2.2.2.2.1 ref i i.isLt.le; omega⟩
  coarse_pos := ⟨by have := h.2.2.2.2.2.2.2.2.1 ref (i + 1) i.isLt; omega⟩

/-- Both grids use the same strengths. -/
def Schedule.TrialStrengths (s : Schedule) (b : ℤ → ℝ) : Prop :=
  b (-1) = s.β ∧ b 0 = s.β ∧
  (∀ i : ℕ, i ≤ s.J → 0 < b i) ∧
  ∀ i : ℕ, i < s.J → 1 / 2 ≤ b (i + 1) / b i ∧ b (i + 1) / b i ≤ 2

/-- Initial and final steps have no auxiliary observations. -/
inductive Stage (J : ℕ)
  | initial
  | observation (i : Fin J)
  | terminal

structure HistoryWeights (r Γ X : Type*) [MeasurableSpace Γ] where
  reference : Measure Γ
  weight : r → Γ → ℝ
  undo : r → Γ → X

def HistoryWeights.Z {r Γ X : Type*} [MeasurableSpace Γ]
    (h : HistoryWeights r Γ X) (z : r) : ℝ :=
  ∫ γ, h.weight z γ ∂h.reference

def HistoryWeights.law {r Γ X : Type*} [MeasurableSpace Γ]
    (h : HistoryWeights r Γ X) (z : r) : Measure Γ :=
  (h.reference.withDensity fun γ => ENNReal.ofReal (h.weight z γ / h.Z z))

def HistoryWeights.reverse {r Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    (h : HistoryWeights r Γ X) (z : r) : Measure X :=
  (h.law z).map (h.undo z)

def initialEnergy {R n : ℕ} [NeZero R] (β : ℝ)
    (Z : Config (Site R R) n → ℝ) (q : Config (Site R R) n) : ℝ :=
  (torusEnergy β q - Real.log (Z q)) / β

def Grid.regularIntegrand {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ)
    (q : Config g.X n) (V : Config g.Y n) : ℝ :=
  Real.exp (-b * (U q + g.Wzero φ q V + d.Dres q (S V))) *
    Z (q, V) * ∏ x, d.ξ (residualChord q (S V) x)

def Grid.regularFactor {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n) : ℝ :=
  ∫ q in chart d.τ, g.regularIntegrand φ d b U S Z q V ∂productUnif g.X n

def Grid.nextEnergy {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b b' : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n) : ℝ :=
  -Real.log (g.regularFactor φ d b U S Z V) / b'

def Grid.conditionalFine {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n) :
    Measure (Config g.X n) :=
  ((productUnif g.X n).restrict (chart d.τ)).withDensity fun q =>
    ENNReal.ofReal (g.regularIntegrand φ d b U S Z q V / g.regularFactor φ d b U S Z V)

def Grid.reverseAverage {n : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (h : HistoryWeights (Config g.X n × Config g.Y n) Γ (Config g.X n))
    (f : Config g.X n → ℝ) (V : Config g.Y n) : ℝ :=
  ∫ q, ∫ γ, f (h.undo (q, V) γ) ∂h.law (q, V)
    ∂g.conditionalFine φ d b U S h.Z V

def compactWeight {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (q : Config (Site R R) n) : ℝ := by
  classical
  exact if q ∈ chart d.τ then Real.exp (-b * (U q + d.V q)) * ∏ x, d.χ q x else 0

def compactZ {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) : ℝ :=
  ∫ q, compactWeight d b U q ∂productUnif (Site R R) n

def compactLaw {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) : Measure (Config (Site R R) n) :=
  (productUnif (Site R R) n).withDensity fun q =>
    ENNReal.ofReal (compactWeight d b U q / compactZ d b U)

def omittedWeight {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (D : Finset (Site R R))
    (q : Config (Site R R) n) : ℝ := by
  classical
  exact if q ∈ chart d.τ ∧ Ecut d.rate q < 8 * d.T then
    Real.exp (-b * (U q + d.V q)) *
      ∏ x, if x ∈ D then (if d.χ q x < 1 then 1 else 0) else d.χ q x
  else 0

def omittedLaw {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (D : Finset (Site R R)) :
    Measure (Config (Site R R) n) :=
  (productUnif (Site R R) n).withDensity fun q =>
    ENNReal.ofReal (omittedWeight d b U D q / compactZ d b U)

def terminalLaw {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U Z : Config (Site R R) n → ℝ) (passes : Bond R → Config (Site R R) n → ℝ)
    (D : Finset (Bond R)) : Measure (Config (Site R R) n) := by
  classical
  exact (productUnif (Site R R) n).withDensity fun q =>
    ENNReal.ofReal (if q ∈ chart d.τ ∧ Ecut d.rate q < d.T then
      Real.exp (-b * (U q + d.V q)) * Z q *
        (∏ e ∈ Finset.univ \ D, passes e q) / compactZ d b U else 0)

/-- Joint reverse law retaining the endpoint and history, for omissions and prefixes. -/
def HistoryWeights.joint {r Γ X : Type*} [MeasurableSpace r] [MeasurableSpace Γ]
    (h : HistoryWeights r Γ X) (z : r) : Measure (r × Γ) :=
  (h.law z).map fun γ => (z, γ)

def Grid.reverseJoint {n : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (h : HistoryWeights (Config g.X n × Config g.Y n) Γ (Config g.X n))
    (V : Config g.Y n) : Measure ((Config g.X n × Config g.Y n) × Γ) :=
  (g.conditionalFine φ d b U S h.Z V).bind fun q => h.joint (q, V)

abbrev Schedule.LevelSite (s : Schedule) (ref : Bool) (i : Fin (s.J + 1)) :=
  Site (s.sideAt ref i) (s.sideAt ref i)

theorem Schedule.levelNeZero (s : Schedule) (h : s.Valid) (ref : Bool)
    (i : Fin (s.J + 1)) : NeZero (s.sideAt ref i) :=
  ⟨by have := h.2.2.2.2.2.2.2.2.1 ref i (by omega); omega⟩

/-- Energies and history partition functions on a single grid. `LawData.Equations` below identifies
the energies with the sequential construction. That `Zinitial`, `Zstep` and `Zterminal` are the
partition functions of the histories is stated in `Stiff.Chain.HistoryEquations`
(`Defs/Stiff/Chain.lean`); `Equations` says nothing on `Zterminal`. -/
structure LawData (s : Schedule) (h : s.Valid) (ref : Bool) where
  U : ∀ i : Fin (s.J + 1), Config (s.LevelSite ref i) s.n → ℝ
  Zinitial : Config (s.LevelSite ref 0) s.n → ℝ
  Zstep : ∀ i : Fin s.J, Config (s.grid h ref i).X s.n ×
    Config (s.grid h ref i).Y s.n → ℝ
  centres : ∀ i : Fin s.J, Config (s.grid h ref i).Y s.n → Config (s.grid h ref i).X s.n
  Zterminal : Config (s.LevelSite ref (Fin.last s.J)) s.n → ℝ

def LawData.LevelLaw {s : Schedule} {h : s.Valid} {ref : Bool}
    (F : LawData s h ref) (d : Tests) (b : ℤ → ℝ) (i : Fin (s.J + 1)) :
    Measure (Config (s.LevelSite ref i) s.n) :=
  letI := s.levelNeZero h ref i
  compactLaw d (b i.val) (F.U i)

def LawData.Equations {s : Schedule} {h : s.Valid} {ref : Bool}
    (F : LawData s h ref) (φ : ℝ → ℝ) (d : Tests) (b : ℤ → ℝ) : Prop :=
  s.TrialStrengths b ∧
  (letI := s.levelNeZero h ref 0
   ∀ q ∈ chart d.τ, 0 < F.Zinitial q ∧ F.U 0 q = initialEnergy s.β F.Zinitial q) ∧
  ∀ (i : Fin s.J), ∀ V ∈ chart d.τ,
    0 < (s.grid h ref i).regularFactor φ d (b i.val)
      (F.U i.castSucc) (F.centres i) (F.Zstep i) V ∧
    F.U i.succ V = (s.grid h ref i).nextEnergy φ d (b i.val) (b (i.val + 1))
      (F.U i.castSucc) (F.centres i) (F.Zstep i) V

def Schedule.trialRatio {s : Schedule} (b : ℤ → ℝ) (i : Fin s.J) : ℝ :=
  b (i.val + 1) / b i.val

/-- The discrepancy bound through a possible first exit (P2:L881–884). -/
def Schedule.BufferBound (s : Schedule) (b : ℤ → ℝ) (C₁ : ℝ) : Prop :=
  ∀ i ≤ s.J, (∀ j < i, s.H ≤ b (j : ℕ)) →
    ∑ j ∈ Finset.range i,
      |logLength s.n (b (j + 1 : ℕ)) - logLength s.n (b (j : ℕ)) + Real.log s.L| ≤ C₁

/-- Pointwise reverse kernels. Their relation to the forward experiment
and their specified values at cutoff zeros are obligations of the history theorem. -/
structure ReverseKernels (s : Schedule) (h : s.Valid) (ref : Bool) where
  initial : ProbabilityTheory.Kernel (Config (s.LevelSite ref 0) s.n)
    (Config (s.LevelSite ref 0) s.n)
  steps : ∀ i : Fin s.J, ProbabilityTheory.Kernel
    (Config (s.grid h ref i).Y s.n) (Config (s.grid h ref i).X s.n)
  terminal : ProbabilityTheory.Kernel (Config (s.LevelSite ref (Fin.last s.J)) s.n)
    (Config (s.LevelSite ref (Fin.last s.J)) s.n)

/-- The functions f_i for 0 ≤ i ≤ J, with f_{-1} supplied as f (P2:L935–938). -/
def ReverseKernels.test {s : Schedule} {h : s.Valid} {ref : Bool}
    (K : ReverseKernels s h ref) (f : Config (s.LevelSite ref 0) s.n → ℝ) :
    ∀ i : Fin (s.J + 1), Config (s.LevelSite ref i) s.n → ℝ :=
  Fin.induction (fun q => ∫ x, f x ∂K.initial q)
    (fun i prev V => ∫ q, prev q ∂K.steps i V)

def LawData.levelVariance {s : Schedule} {h : s.Valid} {ref : Bool}
    (F : LawData s h ref) (d : Tests) (b : ℤ → ℝ) (K : ReverseKernels s h ref)
    (f : Config (s.LevelSite ref 0) s.n → ℝ) (i : Fin (s.J + 1)) : ℝ :=
  ProbabilityTheory.variance (K.test f i) (F.LevelLaw d b i)

end
end SigmaModel.Compact
