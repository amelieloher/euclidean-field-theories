module

public import SigmaModel.Defs.Tilt.Paths
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# u.tilt.component, u.tilt.marginmoment (P2:L5668–5693): shared draws
The representation of the coupled draw. Both runs share the priorities and, for every label and
every number of the attempt, one random seed; the outcome of an attempt is a function of the
present state and of the seed. A run is then a function of its initial state and of the seeds.

The margins are read from the seeds: `splitEvent A` is the event that the two runs in the
closed neighbourhood of `A` differ for the first time after failures in `A` only. Its
probability is at most linear in the initial discrepancy, which gives the moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.Tilt

noncomputable section

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ}

/-- The law of the word of a full run which starts at `r` (P2:L5668–5671). -/
def wordDraw (d : Hist.StepData X Y B J n) (r : Hist.State X Y n) : Measure d.Word :=
  (Hist.wordReference.restrict {h : d.Word | h.Valid ∧ h.1.1 = Finset.univ}).withDensity
    fun h => ENNReal.ofReal (d.forwardDensity ∅ r h)

/-- A sampler of the outcome of one attempt (P2:L5668–5675). For every state the outcome has the
law of the rule; it reads the state only through the pass and failure densities; and a mark is
drawn only where its density is positive. Outside the event `differ` the outcomes at two states
agree, and this event has probability at most `K` times the distance of the densities. The
event is part of the data since the diagonal of the marks need not be measurable. -/
structure IsSampler {block : X → B} {obsBlock : Y → B} (j : MoveRule X Y B block obsBlock n)
    {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (out : Hist.State X Y n × Ω → Unit ⊕ j.Mark)
    (differ : Set ((Hist.State X Y n × Hist.State X Y n) × Ω)) (K : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  measurable : Measurable out
  measurableDiffer : MeasurableSet differ
  law : ∀ r, ν.map (fun w => out (r,w)) =
    ENNReal.ofReal (j.pass r) • Measure.dirac (Sum.inl ()) +
      (j.reference.withDensity fun mark => ENNReal.ofReal (j.fail (r,mark))).map Sum.inr
  reads : ∀ r r' w, j.pass r = j.pass r' → (∀ mark, j.fail (r,mark) = j.fail (r',mark)) →
    out (r,w) = out (r',w)
  support : ∀ r w mark, out (r,w) = Sum.inr mark → 0 < j.fail (r,mark)
  agree : ∀ r r' w, ((r,r'),w) ∉ differ → out (r,w) = out (r',w)
  stable : ∀ r r' δ, |j.pass r - j.pass r'| ≤ δ →
    (∀ mark, |j.fail (r,mark) - j.fail (r',mark)| ≤ δ) →
    ν {w | ((r,r'),w) ∈ differ} ≤ ENNReal.ofReal (K*δ)

/-- Priorities, and one seed for every label and number of the attempt. -/
abbrev Seeds (J : Type) (Ω : J → Type) (N : ℕ) := (J → ℝ) × ((j : J) → Fin (N+1) → Ω j)

def seedLaw {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j)) (N : ℕ) :
    Measure (Seeds J Ω N) :=
  (Measure.pi fun _ : J => Hist.priorityReference).prod
    (Measure.pi fun j => Measure.pi fun _ : Fin (N+1) => ν j)

section run
variable (d : Hist.StepData X Y B J n) {Ω : J → Type}
  (out : ∀ j, Hist.State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)

/-- The labels pending in `S` after the attempts `l`, as in `Hist.Word.pending`. -/
def pendingAfter (S : Finset J) (l : List (Attempt d.rules)) : Finset J :=
  l.foldl (fun A a => match a.2 with
    | none => A.erase a.1
    | some _ => A ∪ (Hist.neighbours d.rules a.1 ∩ S)) S

open Classical in
/-- The label of least priority, with ties broken by the order as in `Hist.Word.Valid`. -/
def nextLabel (p : J → ℝ) (A : Finset J) : Option J :=
  if h : ∃ j ∈ A, ∀ k ∈ A, p j < p k ∨ (p j = p k ∧ j ≤ k) then some h.choose else none

def attemptsOf (l : List (Attempt d.rules)) (j : J) : ℕ := (l.filter fun a => a.1 = j).length

/-- The labels which fail in a list of attempts. -/
def failuresOf (l : List (Attempt d.rules)) : Finset J :=
  ((l.filter fun a => a.2.isSome).map fun a => a.1).toFinset

/-- The first `k` attempts of the run on the labels `S` which starts at `r` (P2:L5668–5678). -/
def sharedRun (S : Finset J) (ω : Seeds J Ω d.budget) (r : Hist.State X Y n) :
    ℕ → List (Attempt d.rules)
  | 0 => []
  | k+1 =>
    let l := sharedRun S ω r k
    match nextLabel ω.1 (pendingAfter d S l) with
    | none => l
    | some j => l ++ [⟨j, (out j (runState r l,
        ω.2 j (Fin.ofNat (d.budget+1) (attemptsOf d l j)))).getRight?⟩]

variable (differ : ∀ j, Set ((Hist.State X Y n × Hist.State X Y n) × Ω j))

/-- The attempt after the first `k` falls into the event where the two outcomes may differ. The
label and the number of the attempt are read from the run of the first state. -/
def differsAt (S : Finset J) (ω : Seeds J Ω d.budget) (r r' : Hist.State X Y n) (k : ℕ) : Prop :=
  let l := sharedRun d out S ω r k
  match nextLabel ω.1 (pendingAfter d S l) with
  | none => False
  | some j => ((runState r l, runState r' (sharedRun d out S ω r' k)),
      ω.2 j (Fin.ofNat (d.budget+1) (attemptsOf d l j))) ∈ differ j

/-- In the closed neighbourhood of `A` the two runs may differ for the first time after some
attempts which failed at labels of `A` only (P2:L5679–5688). -/
def splitEvent (A : Finset J) :
    Set ((Hist.State X Y n × Hist.State X Y n) × Seeds J Ω d.budget) :=
  {z | ∃ k : ℕ, let S := Hist.neighbourhood d.rules A
    (∀ m < k, ¬differsAt d out differ S z.2 z.1.1 z.1.2 m) ∧
    failuresOf d (sharedRun d out S z.2 z.1.1 k) ⊆ A ∧
    differsAt d out differ S z.2 z.1.1 z.1.2 k}

end run

section grid
variable {g : Grid} [LinearOrder g.TestLabel]

/-- The discrepancy of two states on the patches around `A`: fine spins of the children and
observations (P2:L5679–5688). -/
def discrepancy (d : Hist.StepData g.X g.Y g.Y g.TestLabel n) (A : Finset g.TestLabel)
    (r r' : Hist.State g.X g.Y n) : ℝ≥0∞ :=
  ∑ x ∈ componentChildren d A, edist (r.1 x) (r'.1 x) +
    ∑ y ∈ componentPatch d A, edist (r.2 y) (r'.2 y)

/-- A coupling of the words of two runs with margins: the two word laws are its marginals, the
margins have fractional moments, and an output differs only by the initial discrepancy or
through a connected set of failed labels (P2:L5668–5693). -/
def IsWordCoupling (d : Hist.StepData g.X g.Y g.Y g.TestLabel n) (C : ℝ) (P : ℕ) (Cs : ℝ → ℝ)
    (κ : Kernel (Hist.State g.X g.Y n × Hist.State g.X g.Y n)
      ((d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞))) : Prop :=
  IsMarkovKernel κ ∧ ∀ r r', r ∈ d.inputSupport → r' ∈ d.inputSupport →
    Bg.IsCoupling (wordDraw d r) (wordDraw d r') ((κ (r,r')).map Prod.fst) ∧
    (∀ A : Finset g.TestLabel, Hist.connected d.rules A → ∀ a : ℝ, 0 < a → a < 1 →
      (∫⁻ z, (z.2 A)^a ∂κ (r,r')) ≤
        ENNReal.ofReal (Cs a * (1+Real.log d.b)^P * A.card)) ∧
    ∀ᵐ z ∂κ (r,r'), ∀ y : g.Y,
      edist ((runState r z.1.1.attempts).2 y) ((runState r' z.1.2.attempts).2 y) ≤
        edist (r.2 y) (r'.2 y) + ∑ A ∈ connectedTouching d y,
          if A ⊆ z.1.1.1.failures ∪ z.1.2.1.failures then
            ENNReal.ofReal (C^A.card*d.b^P) * z.2 A * discrepancy d A r r'
          else 0

end grid
end
end SigmaModel.Tilt
