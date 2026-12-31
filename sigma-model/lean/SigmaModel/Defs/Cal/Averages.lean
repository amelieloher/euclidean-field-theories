module

public import SigmaModel.Defs.Cal.Reference
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Arithmetic and bump averages, P2:L4819–4825,L4980–4993,L5160
The forward indices increase toward the terminal field. Averages are rectangular
dependent matrices. Parent iteration uses the literal Compact interval map,
including the remainder intervals on the smaller torus.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace SigmaModel.Cal

open Compact Stiff

noncomputable section

variable {s : Schedule} {hs : s.Valid} {ref : Bool}

/-- The site of level `j` above the site `x` of level `i`. Meant for `i ≤ j`: for
`i > j` there is no step and the coordinates are only reduced modulo the other side. -/
def ancestor (s : Schedule) (ref : Bool) (i j : Fin (s.J+1))
    (x : s.LevelSite ref i) : s.LevelSite ref j :=
  let a := (List.range (j.val-i.val)).foldl (fun a k =>
    let l := i.val+k
    let r := s.sideAt ref l - s.L*s.sideAt ref (l+1)
    (axisIndex s.L r a.1, axisIndex s.L r a.2)) (x.1.val,x.2.val)
  ((a.1 : ZMod (s.sideAt ref j)), (a.2 : ZMod (s.sideAt ref j)))

def descendants (s : Schedule) (hs : s.Valid) (ref : Bool) (i j : Fin (s.J+1))
    (D : Finset (s.LevelSite ref j)) : Finset (s.LevelSite ref i) :=
  letI := s.levelNeZero hs ref i
  Finset.univ.filter fun x => ancestor s ref i j x ∈ D

/-- The uniform mean of `f` over all descendants of `y`, for `i ≤ j`. On the reference grid this is
`𝖠^{j-i}` (P2:L4820); on the actual grid, with blocks of different sizes, it differs from the
iterated mean over children. -/
def average (s : Schedule) (hs : s.Valid) (ref : Bool) (i j : Fin (s.J+1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite ref i → E) (y : s.LevelSite ref j) : E :=
  let D := descendants s hs ref i j {y}
  (D.card : ℝ)⁻¹ • ∑ x ∈ D, f x

def bumpWeight (s : Schedule) (hs : s.Valid) (ref : Bool) (φ : ℝ → ℝ)
    (i j : Fin (s.J+1)) (y : s.LevelSite ref j) (x : s.LevelSite ref i) : ℝ :=
  if ancestor s ref i j x = y then
    ∏ k ∈ (Finset.univ.filter fun k : Fin s.J => i.val ≤ k.val ∧ k.val < j.val),
      (s.grid hs ref k).Q φ (ancestor s ref i k.succ x) (ancestor s ref i k.castSucc x)
  else 0

/-- The composition of the bump block averages from level `i` to level `j`, meant for `i ≤ j` (for
`i > j` it has no meaning). -/
def bumpAverage (s : Schedule) (hs : s.Valid) (ref : Bool) (φ : ℝ → ℝ)
    (i j : Fin (s.J+1)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite ref i → E) (y : s.LevelSite ref j) : E :=
  letI := s.levelNeZero hs ref i
  ∑ x : s.LevelSite ref i, bumpWeight s hs ref φ i j y x • f x

def Run.X (hs : s.Valid) (i : Fin (s.J+1)) (r : Run s ref) (y : s.LevelSite ref i) :
    Amb s.n :=
  s.β ^ spinNu s.n 1 • average s hs ref 0 i (fun x => (r.q x : Amb s.n)) y

def Run.U (D : Chain s hs) (i : Fin (s.J+1)) (r : Run s ref) (y : s.LevelSite ref i) :
    Amb s.n :=
  (D.b i.val) ^ (-spinNu s.n 1) • r.X hs i y

def logScale (b : ℝ) : ℝ := Real.log (2+b)

def longLag (b : ℝ) : ℕ := ⌈logScale b ^ 2⌉₊

def bumpLag (b : ℝ) : ℕ := ⌈2 * logScale b ^ 2⌉₊

def Reference.restart {D : Chain s hs} (E : Reference D ref) (i : Fin (s.J+1))
    (ν : Measure (Level s ref i)) : Measure (Run s ref) := E.givenV i ∘ₘ ν

def Reference.fromEnd {D : Chain s hs} (E : Reference D ref)
    (ν : Measure (Level s ref (Fin.last s.J))) : Measure (Run s ref) :=
  E.restart (Fin.last s.J) ν

def Reference.T0 {D : Chain s hs} (E : Reference D ref) (T : Measure (Run s ref)) :
    Measure (Run s ref) := E.fromEnd (T.map (Run.v (Fin.last s.J)))

def Reference.Uk {D : Chain s hs} (E : Reference D ref) (i : Fin (s.J+1))
    (T : Measure (Run s ref)) : Measure (Run s ref) :=
  E.restart i ((E.T0 T).map (Run.v i))

def Reference.meanX {D : Chain s hs} (E : Reference D ref) (i j : Fin (s.J+1))
    (V : Level s ref i) (x : s.LevelSite ref j) : Amb s.n :=
  ∫ r, r.X hs j x ∂E.givenV i V

def Reference.Y {D : Chain s hs} (E : Reference D ref) (i j : Fin (s.J+1))
    (M : Level s ref i) (x : s.LevelSite ref j) : Amb s.n :=
  ∫ V, E.meanX i j V x ∂E.appendReverse i M

/-- Sitewise Lp bounds retain the integrability guard. -/
def fieldLpLe {Ω I F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) (p : ℝ≥0) (f : Ω → I → F) (c : ℝ) : Prop :=
  ∀ x, MemLp (fun r => f r x) (p : ℝ≥0∞) μ ∧
    euclidLp μ p (fun r => f r x) ≤ c

def bondLp {s : Schedule} (ref : Bool) (i : Fin (s.J+1))
    (hs : s.Valid) (μ : Measure (Run s ref)) (p : ℝ≥0) : ℝ :=
  letI := s.levelNeZero hs ref i
  ⨆ e : Bond (s.sideAt ref i), euclidLp μ p (fun r => chord (r.v i) e)

end
end SigmaModel.Cal
