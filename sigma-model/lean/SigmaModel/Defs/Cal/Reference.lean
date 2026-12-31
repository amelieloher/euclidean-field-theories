module

public import SigmaModel.Defs.Cal.Sampling
public import SigmaModel.Defs.Stiff.Chain
public import SigmaModel.Defs.Spin.Amplitude
public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Reference experiment, P2:L4546–4552,L4573–4582,L4654,L4712–4721,L4819–4825
Indices are the existing forward indices i: paper's j is J-i.
The core retains microscopic spins and every intermediate spin field.
The final vertex draw is additional to the appended vertex draw at i=J.
Pointwise kernels are data; their identification and support are theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.Cal

open Compact Stiff

noncomputable section

abbrev Level (s : Schedule) (ref : Bool) (i : Fin (s.J+1)) :=
  Config (s.LevelSite ref i) s.n

abbrev VArray (s : Schedule) (ref : Bool) (i : Fin (s.J+1)) :=
  Vertices (s.sideAt ref i) s.mesh s.n

abbrev Core (s : Schedule) (ref : Bool) :=
  Level s ref 0 × ((i : Fin (s.J+1)) → Level s ref i)

abbrev Draws (s : Schedule) (ref : Bool) :=
  VArray s ref (Fin.last s.J) × ((i : Fin (s.J+1)) → VArray s ref i)

abbrev Run (s : Schedule) (ref : Bool) := Core s ref × Draws s ref

abbrev Prefix (s : Schedule) (ref : Bool) (i : Fin (s.J+1)) :=
  Level s ref 0 × ((k : {k : Fin (s.J+1) // k ≤ i}) → Level s ref k.val)

def Run.prefix {s : Schedule} {ref : Bool} (i : Fin (s.J+1)) (r : Run s ref) :
    Prefix s ref i := (r.1.1, fun k => r.1.2 k.val)

def Run.q {s : Schedule} {ref : Bool} (r : Run s ref) : Level s ref 0 := r.1.1

def Run.v {s : Schedule} {ref : Bool} (i : Fin (s.J+1)) (r : Run s ref) :
    Level s ref i := r.1.2 i

def Run.ω {s : Schedule} {ref : Bool} (r : Run s ref) :
    VArray s ref (Fin.last s.J) := r.2.1

def Run.ωApp {s : Schedule} {ref : Bool} (i : Fin (s.J+1)) (r : Run s ref) :
    VArray s ref i := r.2.2 i

def Run.M {s : Schedule} {ref : Bool} (S : Samplers s.n) (i : Fin (s.J+1))
    (r : Run s ref) : Level s ref i :=
  output (K := s.mesh) S (r.ωApp i)

def depth {s : Schedule} (i : Fin (s.J+1)) : ℕ := s.J-i.val

def levelAt (s : Schedule) (j : ℕ) (hj : j ≤ s.J) : Fin (s.J+1) :=
  ⟨s.J-j, by omega⟩

def Appendix (s : Schedule) (ref : Bool) :=
  ∀ i : Fin (s.J+1), MarkedStage (s.LevelSite ref i) Empty (s.LevelSite ref i)
    (Bond (s.sideAt ref i)) s.n

variable {s : Schedule} {hs : s.Valid} {ref : Bool}

structure Reference (D : Chain s hs) (ref : Bool) where
  samplers : Samplers s.n
  appended : Appendix s ref
  P : Measure (Run s ref)
  reverse : ReverseKernels s hs ref
  appendReverse : ∀ i : Fin (s.J+1), Kernel (Level s ref i) (Level s ref i)
  observe : ∀ i : Fin (s.J+1), Kernel (Level s ref i) (VArray s ref i)
  vertexBack : ∀ i : Fin (s.J+1), Kernel (Level s ref i) (VArray s ref i)
  vertexSite : ∀ i : Fin (s.J+1), Site (s.sideAt ref i / s.mesh) (s.sideAt ref i / s.mesh) →
    Kernel (Level s ref i) (Vertex s.n)
  givenV : ∀ i : Fin (s.J+1), Kernel (Level s ref i) (Run s ref)
  jointDraws : Kernel (Core s ref) (Draws s ref)

def levelSupport (D : Chain s hs) (t : Tests) (ref : Bool) (i : Fin (s.J+1)) :
    Set (Level s ref i) :=
  letI := s.levelNeZero hs ref i
  closure {q | 0 < compactWeight t (D.b i.val) ((D.laws ref).U i) q}

def outputSupport (s : Schedule) (ref : Bool) (i : Fin (s.J+1))
    (a₂ : ℝ) (cut : PassProfile 1 2) : Set (Level s ref i) :=
  closure {q | ∀ e : Bond (s.sideAt ref i), 0 < terminalPass s.mesh 8 a₂ cut q e}

def Reference.appendZ {D : Chain s hs} (E : Reference D ref) (i : Fin (s.J+1))
    (q : Level s ref i) : ℝ :=
  letI := s.levelNeZero hs ref i
  letI := (E.appended i).order
  (E.appended i).data.Z ∅ (Hist.spinState q)

def Reference.W {D : Chain s hs} (E : Reference D ref) (t : Tests) (i : Fin (s.J+1))
    (q : Level s ref i) : ℝ :=
  letI := s.levelNeZero hs ref i
  terminalEnergy t (D.b i.val) ((D.laws ref).U i) (E.appendZ i) q

def Reference.Markov {D : Chain s hs} (E : Reference D ref) : Prop :=
  IsProbabilityMeasure E.P ∧ IsMarkovKernel E.reverse.initial ∧
  IsMarkovKernel E.reverse.terminal ∧ (∀ i, IsMarkovKernel (E.reverse.steps i)) ∧
  (∀ i, IsMarkovKernel (E.appendReverse i)) ∧
  (∀ i, IsMarkovKernel (E.observe i)) ∧ (∀ i, IsMarkovKernel (E.givenV i)) ∧
  (∀ i, IsMarkovKernel (E.vertexBack i)) ∧ (∀ i y, IsMarkovKernel (E.vertexSite i y)) ∧
  IsMarkovKernel E.jointDraws

/-- Each actual reverse formula is read on the closed support. -/
def Reference.ReverseEquations {D : Chain s hs} (E : Reference D ref)
    (φ : ℝ → ℝ) (t : Tests) (a₂ : ℝ) (cut : PassProfile 1 2) : Prop :=
  (letI := s.levelNeZero hs ref (0 : Fin (s.J+1))
   letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
   letI := (D.initial ref).order
   ∀ V ∈ levelSupport D t ref 0,
    E.reverse.initial V = ((D.initial ref).data.weights ∅).reverse (Hist.spinState V)) ∧
  (∀ (i : Fin s.J), letI := (D.steps ref i).order
    ∀ V, V ∈ levelSupport D t ref i.succ →
    E.reverse.steps i V =
      ((s.grid hs ref i).reverseJoint φ t (D.b i.val) ((D.laws ref).U i.castSucc)
        ((D.laws ref).centres i) ((D.steps ref i).data.weights ∅) V).map
        (fun z => ((D.steps ref i).data.weights ∅).undo z.1 z.2)) ∧
  (∀ i, letI := s.levelNeZero hs ref i
    letI := (E.appended i).order
    ∀ V, V ∈ outputSupport s ref i a₂ cut →
    E.appendReverse i V = ((E.appended i).data.weights ∅).reverse (Hist.spinState V)) ∧
  (letI := s.levelNeZero hs ref (Fin.last s.J)
   letI := (D.terminal ref).order
   ∀ V ∈ outputSupport s ref (Fin.last s.J) a₂ cut,
    E.reverse.terminal V = ((D.terminal ref).data.weights ∅).reverse (Hist.spinState V))

/-- The experiment uses the actual compact laws and the independent terminal draws.
The disintegration given a level and the recursive fine-prefix law are both
needed: the latter specifies the reverse run at zero-probability inputs. -/
def Reference.LawEquations {D : Chain s hs} (E : Reference D ref)
    (t : Tests) : Prop :=
  (letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
   E.P.map Run.q = torusLaw s.β (s.sideAt ref 0) (s.sideAt ref 0) s.n) ∧
  (∀ i, E.P.map (Run.v i) = (D.laws ref).LevelLaw t D.b i) ∧
  (∀ i, E.P.map (fun r => (r.v i,r)) =
    (E.P.map (Run.v i)) ⊗ₘ E.givenV i) ∧
  (∀ i V, V ∈ levelSupport D t ref i →
    (∀ᵐ r ∂E.givenV i V, r.v i = V ∧
      ∀ k ≤ i, r.v k ∈ levelSupport D t ref k)) ∧
  (∀ V ∈ levelSupport D t ref 0, (E.givenV 0 V).map Run.q = E.reverse.initial V) ∧
  (∀ i : Fin s.J, ∀ V ∈ levelSupport D t ref i.succ,
    (E.givenV i.succ V).map (Run.prefix i.castSucc) =
      ((E.givenV i.castSucc).map (Run.prefix i.castSucc)) ∘ₘ E.reverse.steps i V) ∧
  (∀ r, E.jointDraws r =
    ((E.observe (Fin.last s.J)) (r.2 (Fin.last s.J))).prod
      (Measure.pi fun i => E.observe i (r.2 i))) ∧
  E.P = (E.P.map Prod.fst) ⊗ₘ E.jointDraws

end
end SigmaModel.Cal
