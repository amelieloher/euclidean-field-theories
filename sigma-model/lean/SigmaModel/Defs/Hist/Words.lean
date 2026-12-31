module

public import SigmaModel.Defs.Compact.Moves
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# x.hist.schedule, x.hist.history (P2:L1781–1785, L1823–1837, L1931–1947)

A finite labelled word carries priorities on its initial pending set and one
mark on each failed attempt. The reference includes zero-weight words.
Collections use the least failing label as their unique occupied slot.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Hist

noncomputable section

open Compact

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} {block : X → B} {obsBlock : Y → B}

abbrev State (X Y : Type) (n : ℕ) := Config X n × Config Y n

abbrev Shape (J : Type) (budget : ℕ) :=
  Finset J × (Σ m : Fin (budget + 1), Fin m.val → J × Bool)

variable (rules : J → MoveRule X Y B block obsBlock n) {budget : ℕ}

def neighbours (j : J) : Finset J := by
  classical
  exact insert j (Finset.univ.filter fun k => adjacent rules j k)

def neighbourhood (A : Finset J) : Finset J :=
  A.biUnion (neighbours rules)

def squareAdjacent (j k : J) : Prop :=
  (neighbours rules j ∩ neighbours rules k).Nonempty

def connected (A : Finset J) : Prop :=
  A.Nonempty ∧ ∀ j ∈ A, ∀ k ∈ A,
    Relation.ReflTransGen (fun a b : J => a ∈ A ∧ b ∈ A ∧ squareAdjacent rules a b) j k

def Shape.failures (s : Shape J budget) : Finset J :=
  (Finset.univ.filter fun i => (s.2.2 i).2 = true).image fun i => (s.2.2 i).1

def Shape.count (s : Shape J budget) : ℕ :=
  (Finset.univ.filter fun i => (s.2.2 i).2 = true).card

abbrev Marks (s : Shape J budget) :=
  (i : Fin s.2.1.val) → Unit ⊕ (rules (s.2.2 i).1).Mark

abbrev Word := Σ s : Shape J budget, (s.1 → ℝ) × Marks rules s

variable {rules}

def Word.priority (g : Word rules (budget := budget)) (j : J) : ℝ :=
  if h : j ∈ g.1.1 then g.2.1 ⟨j, h⟩ else 0

def Word.attempt (g : Word rules (budget := budget)) (i : Fin g.1.2.1.val) :
    Attempt rules :=
  ⟨(g.1.2.2 i).1, (g.2.2 i).getRight?⟩

def Word.attempts (g : Word rules (budget := budget)) : List (Attempt rules) :=
  List.ofFn g.attempt

def Word.pending (g : Word rules (budget := budget)) (k : ℕ) : Finset J :=
  (g.attempts.take k).foldl (fun A a =>
    match a.2 with
    | none => A.erase a.1
    | some _ => A ∪ (neighbours rules a.1 ∩ g.1.1)) g.1.1

def Word.Valid (g : Word rules (budget := budget)) : Prop :=
  (∀ j ∈ g.1.1, 0 ≤ g.priority j ∧ g.priority j ≤ 1) ∧
  (∀ i : Fin g.1.2.1.val,
    let a := g.attempt i
    let A := g.pending i.val
    a.1 ∈ A ∧ (a.2.isSome = (g.1.2.2 i).2) ∧
      (∀ k ∈ A, g.priority a.1 < g.priority k ∨
        (g.priority a.1 = g.priority k ∧ a.1 ≤ k))) ∧
  g.pending g.1.2.1.val = ∅

def Word.IsHistory (cap : ℕ) (g : Word rules (budget := budget)) : Prop :=
  g.Valid ∧ connected rules g.1.failures ∧
    g.1.1 = neighbourhood rules g.1.failures ∧ g.1.count ≤ cap

def Word.sites (g : Word rules (budget := budget)) : Finset B :=
  g.1.1.biUnion fun j => (rules j).patch

def Word.moving (g : Word rules (budget := budget)) : Finset B :=
  g.1.failures.biUnion fun j => (rules j).moving

def Word.compatible (g h : Word rules (budget := budget)) : Prop :=
  Disjoint g.1.1 h.1.1

def Word.undo (g : Word rules (budget := budget)) (r : State X Y n) : State X Y n :=
  g.attempts.reverse.foldl (fun z a => (attemptMap a).symm z) r

def markReference (s : Shape J budget) (i : Fin s.2.1.val) :
    Measure (Unit ⊕ (rules (s.2.2 i).1).Mark) :=
  if (s.2.2 i).2 then (rules (s.2.2 i).1).reference.map Sum.inr
  else Measure.dirac (Sum.inl ())

def priorityReference : Measure ℝ := volume.restrict (Set.Icc 0 1)

def wordReference : Measure (Word rules (budget := budget)) :=
  Measure.sum fun s : Shape J budget =>
    ((Measure.pi fun _ : s.1 => priorityReference).prod
      (Measure.pi (markReference (rules := rules) s))).map (Sigma.mk s)

def historyReference (cap : ℕ) : Measure (Word rules (budget := budget)) :=
  wordReference.restrict {g | g.IsHistory cap}

abbrev Collection (rules : J → MoveRule X Y B block obsBlock n) (budget : ℕ) :=
  J → Unit ⊕ Word rules (budget := budget)

def empty : Collection rules budget := fun _ => Sum.inl ()

def members (γ : Collection rules budget) : Finset J :=
  Finset.univ.filter fun j => (γ j).isRight

def memberList (γ : Collection rules budget) : List (Word rules (budget := budget)) :=
  (members γ).sort.filterMap fun j => (γ j).getRight?

def Collection.Valid (cap : ℕ) (γ : Collection rules budget) : Prop :=
  (∀ j g, γ j = Sum.inr g → g.IsHistory cap ∧ j ∈ g.1.failures ∧
    ∀ k ∈ g.1.failures, j ≤ k) ∧
  ∀ j k g h, j ≠ k → γ j = Sum.inr g → γ k = Sum.inr h → g.compatible h

def Collection.undo (γ : Collection rules budget) (r : State X Y n) : State X Y n :=
  (memberList γ).foldl (fun z g => g.undo z) r

def Collection.erase (γ : Collection rules budget) (j : J) : Collection rules budget :=
  Function.update γ j (Sum.inl ())

def Collection.insert (γ : Collection rules budget) (g : Word rules (budget := budget)) :
    Collection rules budget := by
  classical
  exact if h : g.1.failures.Nonempty then
    Function.update γ (g.1.failures.min' h) (Sum.inr g) else γ

def collectionReference (cap : ℕ) : Measure (Collection rules budget) :=
  (Measure.pi fun j : J => Measure.dirac (Sum.inl ()) +
    ((historyReference (rules := rules) (budget := budget) cap).restrict
      {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map Sum.inr).restrict
    {γ | Collection.Valid cap γ}


/-- Restrict a full run to a component's closed neighbourhood. -/
def Word.restrict (g : Word rules (budget := budget)) (A : Finset J) :
    Word rules (budget := budget) := by
  let positions := (List.finRange g.1.2.1.val).filter fun i => (g.attempt i).1 ∈ A
  have h : positions.length ≤ budget := by
    have hp := List.length_filter_le (fun i : Fin g.1.2.1.val =>
      decide ((g.attempt i).1 ∈ A)) (List.finRange g.1.2.1.val)
    simp only [List.length_finRange] at hp
    exact hp.trans (Nat.le_of_lt_succ g.1.2.1.isLt)
  exact ⟨(A, ⟨⟨positions.length, Nat.lt_succ_of_le h⟩,
    fun i => g.1.2.2 (positions.get i)⟩),
    (fun j => g.priority j), fun i => g.2.2 (positions.get i)⟩

def Word.component (g : Word rules (budget := budget)) (j : J) : Finset J := by
  classical
  exact g.1.failures.filter fun k => Relation.ReflTransGen
    (fun a b => a ∈ g.1.failures ∧ b ∈ g.1.failures ∧ squareAdjacent rules a b) j k

def Word.collection (g : Word rules (budget := budget)) : Collection rules budget := by
  classical
  exact fun j =>
    if j ∈ g.1.failures ∧ (∀ k ∈ g.component j, j ≤ k) then
      Sum.inr (g.restrict (neighbourhood rules (g.component j)))
    else Sum.inl ()

def Word.finish (g : Word rules (budget := budget)) (r : State X Y n) :
    State X Y n × Collection rules budget :=
  (runState r g.attempts, g.collection)

end
end SigmaModel.Hist


