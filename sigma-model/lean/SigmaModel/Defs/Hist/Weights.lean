module

public import SigmaModel.Defs.Hist.Words
public import SigmaModel.Defs.Moves.Rules

/-!
# x.hist.inverse, x.hist.omit (P2:L1787–1800, L1883–1890)
# x.hist.incoming (P2:L1968–1980)

One step of either grid, with no observation sites at the initial and terminal
steps. All parameters and cutoffs are those of the marked rules. A history's
weight uses its actual inverse word, not a chosen preimage.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.Hist

open Compact

noncomputable section

variable {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}

def jointJet {m : ℕ} (f : State X Y n → ℝ) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) : ℝ :=
  jet (f ∘ splitState) (joinState r) I v

def SmoothOn (f : State X Y n → ℝ) (D : Set (State X Y n)) : Prop :=
  ContDiffOn ℝ ∞ (normalizedExtension (f ∘ splitState))
    (ambientChart (splitState ⁻¹' D))

structure StepData (X Y B J : Type) [DecidableEq B] (n : ℕ) where
  block : X → B
  obsBlock : Y → B
  rules : J → MoveRule X Y B block obsBlock n
  b : ℝ
  energy : State X Y n → ℝ
  chart : Set (State X Y n)
  running : Set (State X Y n)
  output : Set (State X Y n)
  cutoff : X ⊕ Y → State X Y n → ℝ
  cutoffPatch : X ⊕ Y → Finset B
  pathEquiv : (j : J) → (rules j).Mark → ℝ → State X Y n ≃ State X Y n
  hasPaths : Bool
  budget : ℕ
  cap : ℕ

variable (d : StepData X Y B J n)

abbrev StepData.Word := Hist.Word d.rules (budget := d.budget)
abbrev StepData.Collection := Hist.Collection d.rules d.budget

def StepData.invJac (j : J) (mark : (d.rules j).Mark) (r : State X Y n) : ℝ :=
  areaJac (stateMap ((d.rules j).map mark).symm) (joinState r)

def StepData.pathInvJac (j : J) (mark : (d.rules j).Mark) (s : ℝ)
    (r : State X Y n) : ℝ :=
  areaJac (stateMap (d.pathEquiv j mark s).symm) (joinState r)

def StepData.area (_d : StepData X Y B J n) : Measure (State X Y n) :=
  (productUnif X n).prod (productUnif Y n)

def StepData.inWeight (r : State X Y n) : ℝ := by
  classical
  exact if r ∈ d.chart then
    Real.exp (-d.b * d.energy r) * ∏ z, d.cutoff z r else 0

def StepData.input : Measure (State X Y n) :=
  normalize (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r))

def StepData.inputSupport : Set (State X Y n) :=
  closure {r | 0 < d.inWeight r}

def StepData.cutoffsFor (g : d.Word) : Finset (X ⊕ Y) :=
  Finset.univ.filter fun z => (d.cutoffPatch z ∩ g.moving).Nonempty

def StepData.preTest (g : d.Word) (r : State X Y n) (i : ℕ) : State X Y n :=
  ((g.attempts.drop i).reverse).foldl (fun z a => (attemptMap a).symm z) r

def StepData.last (g : d.Word) (i : Fin g.1.2.1.val) : Prop :=
  ∀ j : Fin g.1.2.1.val, i < j → (g.attempt j).1 ≠ (g.attempt i).1

def StepData.attemptDensity (g : d.Word) (r : State X Y n)
    (i : Fin g.1.2.1.val) : ℝ :=
  match (g.attempt i).2 with
  | none => (d.rules (g.attempt i).1).pass (d.preTest g r i.val)
  | some mark => (d.rules (g.attempt i).1).fail (d.preTest g r i.val, mark)

def StepData.jacobian (g : d.Word) (r : State X Y n) : ℝ :=
  ∏ i : Fin g.1.2.1.val, match (g.attempt i).2 with
    | none => 1
    | some mark => d.invJac (g.attempt i).1 mark (d.preTest g r (i.val + 1))

def StepData.localWeight (g : d.Word) (r : State X Y n) : ℝ := by
  classical
  exact d.jacobian g r *
    (∏ i : Fin g.1.2.1.val, if d.last g i then 1 else d.attemptDensity g r i) *
    ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r)

def StepData.closedSupport (g : d.Word) : Set (State X Y n) :=
  closure {r | 0 < d.localWeight g r}

def StepData.exponent (r : State X Y n) (γ : d.Collection) : ℝ :=
  -d.b * (d.energy (Collection.undo γ r) - d.energy r)

def StepData.active (E : Set d.Word) (r : State X Y n) (γ : d.Collection) : Prop :=
  r ∈ d.chart ∧ Collection.Valid d.cap γ ∧
  ∀ g ∈ memberList γ, g ∉ E ∧ 0 < d.localWeight g r

def StepData.weight (E : Set d.Word) (r : State X Y n) (γ : d.Collection) : ℝ := by
  classical
  exact if d.active E r γ then
    Real.exp (d.exponent r γ) * ((memberList γ).map fun g => d.localWeight g r).prod
  else 0

def StepData.weights (E : Set d.Word) :
    HistoryWeights (State X Y n) d.Collection (Config X n) where
  reference := collectionReference d.cap
  weight := d.weight E
  undo r γ := (Collection.undo γ r).1

def StepData.Z (E : Set d.Word) (r : State X Y n) : ℝ := (d.weights E).Z r

def StepData.π (E : Set d.Word) (r : State X Y n) : Measure d.Collection :=
  (d.weights E).law r

/-- Attempt indices count from one, independently at each label. -/
def StepData.index (g : d.Word) (i : Fin g.1.2.1.val) : J × ℕ :=
  ((g.attempt i).1,
    ((g.attempts.take i.val).filter fun a => a.1 = (g.attempt i).1).length + 1)

def StepData.forwardDensity (F : Finset (J × ℕ)) (r : State X Y n) (g : d.Word) : ℝ :=
  ∏ i : Fin g.1.2.1.val,
    let pre := runState r (g.attempts.take i.val)
    if d.index g i ∈ F then (if (g.attempt i).2.isNone then 1 else 0)
    else match (g.attempt i).2 with
      | none => (d.rules (g.attempt i).1).pass pre
      | some mark => (d.rules (g.attempt i).1).fail (pre, mark)

def StepData.restrictedRunLaw (S : Finset J) (F : Finset (J × ℕ)) :
    Measure (State X Y n × d.Word) :=
  (d.input.prod (wordReference.restrict {g : d.Word | g.Valid ∧ g.1.1 = S}))
    |>.withDensity fun z => ENNReal.ofReal (d.forwardDensity F z.1 z.2)

def StepData.runLaw (F : Finset (J × ℕ)) : Measure (State X Y n × d.Word) :=
  d.restrictedRunLaw Finset.univ F

def StepData.forceOutside (S : Finset J) : Finset (J × ℕ) :=
  (Finset.univ \ S) ×ˢ (Finset.range (d.budget + 1))

/-- The output density on the specified output domain. -/
def StepData.jointLaw : Measure (State X Y n × d.Collection) := by
  classical
  exact (d.area.prod (d.weights ∅).reference).withDensity fun z =>
    ENNReal.ofReal (if z.1 ∈ d.output then
      Real.exp (-d.b * d.energy z.1) * d.weight ∅ z.1 z.2 *
        (∏ j, (d.rules j).pass z.1) / (∫ r, d.inWeight r ∂d.area)
    else 0)

end
end SigmaModel.Hist



