module

public import SigmaModel.Defs.Cal.Setup

/-!
# l.cal.entropy, P2:L4723–4729
Both directions of adjacent observations and of the terminal and appended
cutoffs. Distances are measured on the coarser grid at a grid change.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Cal

open Compact Stiff

noncomputable section

inductive Transition (s : Schedule)
  | backward (i : Fin s.J)
  | forward (i : Fin s.J)
  | append (i : Fin (s.J+1)) (undo : Bool)
  | terminal (undo : Bool)

def Transition.isForward {s : Schedule} : Transition s → Prop
  | .forward _ => True
  | .append _ false => True
  | .terminal false => True
  | _ => False

def Transition.source {s : Schedule} : Transition s → Fin (s.J+1)
  | .backward i => i.succ
  | .forward i => i.castSucc
  | .append i _ => i
  | .terminal _ => Fin.last s.J

def Transition.target {s : Schedule} : Transition s → Fin (s.J+1)
  | .backward i => i.castSucc
  | .forward i => i.succ
  | .append i _ => i
  | .terminal _ => Fin.last s.J

def Transition.coarse {s : Schedule} (T : Transition s) : Fin (s.J+1) :=
  max T.source T.target

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}

def Transition.input (E : Reference D ref) (T : Transition s) :
    Run s ref → Level s ref T.source :=
  match T with
  | .backward i => Run.v i.succ
  | .forward i => Run.v i.castSucc
  | .append i false => Run.v i
  | .append i true => Run.M E.samplers i
  | .terminal false => Run.v (Fin.last s.J)
  | .terminal true => fun z => output (K := s.mesh) E.samplers z.ω

def Transition.result (E : Reference D ref) (T : Transition s) :
    Run s ref → Level s ref T.target :=
  match T with
  | .backward i => Run.v i.castSucc
  | .forward i => Run.v i.succ
  | .append i false => Run.M E.samplers i
  | .append i true => Run.v i
  | .terminal false => fun z => output (K := s.mesh) E.samplers z.ω
  | .terminal true => Run.v (Fin.last s.J)

def Transition.kernel (E : Reference D ref) (T : Transition s) :
    Kernel (Level s ref T.source) (Level s ref T.target) :=
  match T with
  | .backward i => E.reverse.steps i
  | .forward i => (E.givenV i.castSucc).map (Run.v i.succ)
  | .append i false => (E.observe i).map (output (K := s.mesh) E.samplers)
  | .append i true => E.appendReverse i
  | .terminal false => (E.observe (Fin.last s.J)).map (output (K := s.mesh) E.samplers)
  | .terminal true => E.reverse.terminal

def Transition.inputWindow (hs : s.Valid) (ref : Bool) (T : Transition s)
    (A : Finset (s.LevelSite ref T.target)) (radius : ℕ) :
    Finset (s.LevelSite ref T.source) :=
  letI := s.levelNeZero hs ref T.coarse
  descendants s hs ref T.source T.coarse
    (Compact.neighbourhood (A.image (ancestor s ref T.target T.coarse)) radius)

def Transition.windowsValid (ref : Bool) (T : Transition s) {m : ℕ}
    (A : Fin m → Finset (s.LevelSite ref T.target)) (diam mult : ℕ) : Prop :=
  let B := fun a => (A a).image (ancestor s ref T.target (Fin.last s.J))
  (∀ a, (A a).Nonempty ∧ Hist.setDiameter (B a) ≤ diam) ∧
    ∀ y : s.LevelSite ref (Fin.last s.J),
      (Finset.univ.filter fun a => y ∈ B a).card ≤ mult

def restrictField {I : Type*} (A : Finset I) {X : Type*} (q : I → X) : A → X :=
  fun x => q x.val

/-- Joint windows visited from the terminal level to i, and the appended output. -/
abbrev JointWindows (s : Schedule) (ref : Bool) (i : Fin (s.J+1)) :=
  ((j : {j : Fin (s.J+1) // i ≤ j}) → Finset (s.LevelSite ref j.val)) ×
    Finset (s.LevelSite ref i)

def JointWindows.project {i : Fin (s.J+1)} (A : JointWindows s ref i) :
    Finset (s.LevelSite ref (Fin.last s.J)) :=
  Finset.univ.biUnion (fun j =>
    (A.1 j).image (ancestor s ref j.val (Fin.last s.J))) ∪
    A.2.image (ancestor s ref i (Fin.last s.J))

def JointWindows.read {i : Fin (s.J+1)} (A : JointWindows s ref i)
    (E : Reference D ref) (z : Run s ref) :
    ((j : {j : Fin (s.J+1) // i ≤ j}) → Config (A.1 j) s.n) × Config A.2 s.n :=
  (fun j => restrictField (A.1 j) (z.v j.val), restrictField A.2 (z.M E.samplers i))

def JointWindows.valid {i : Fin (s.J+1)} {m : ℕ} (A : Fin m → JointWindows s ref i)
    (diam mult : ℕ) : Prop :=
  (∀ a, (A a).project.Nonempty ∧ Hist.setDiameter (A a).project ≤ diam) ∧
    ∀ y : s.LevelSite ref (Fin.last s.J),
      (Finset.univ.filter fun a => y ∈ (A a).project).card ≤ mult

end
end SigmaModel.Cal
