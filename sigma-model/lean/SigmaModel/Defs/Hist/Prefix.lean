module

public import SigmaModel.Defs.Hist.Hypotheses

/-!
# x.hist.omit, l.hist.prefix (P2:L1883–1963)

Prefix orders refer to occurrences in the original complete word. Reordering
never changes the selected marks or their original per-label attempt indices.
The two fine endpoints use the same partition of the pair law.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.Hist

noncomputable section

open Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

/-- The enlarged input domain and original normalizer are used for omissions. -/
def StepData.omittedInput (D : Finset X) : Measure (Config X n) := by
  classical
  exact (d.area.withDensity fun r => ENNReal.ofReal (if r ∈ d.chart then
    Real.exp (-d.b * d.energy r) *
      (∏ x : X, if x ∈ D then (if d.cutoff (Sum.inl x) r < 1 then 1 else 0)
        else d.cutoff (Sum.inl x) r) *
      (∏ y : Y, d.cutoff (Sum.inr y) r) / (∫ r, d.inWeight r ∂d.area)
    else 0)).map Prod.fst

/-- A genuine enlarged input constraint, e.g. E_cut < 8T. -/
def StepData.omittedInputOn (U : Set (Config X n)) (D : Finset X) : Measure (Config X n) :=
  (d.omittedInput D).restrict U

abbrev PrefixOrder := (g : d.Word) → J → List (Fin g.1.2.1.val)

def occurrenceAdjacent (g : d.Word) (i k : Fin g.1.2.1.val) : Prop :=
  squareAdjacent d.rules (g.attempt i).1 (g.attempt k).1

def PrefixOrder.Good (o : PrefixOrder d) : Prop :=
  ∀ g : d.Word, g.Valid → g.1.1 = Finset.univ → ∀ j : J,
    (o g j).Nodup ∧
    (∀ i, i ∈ o g j ↔ (g.attempt i).2.isSome ∧
      (g.attempt i).1 ∈ g.component j ∧ j ∈ g.1.failures) ∧
    (∀ k ∈ g.component j, o g k = o g j) ∧
    (∀ i k, k ∈ o g j → (g.attempt i).2.isSome → i < k →
      occurrenceAdjacent d g i k → i ∈ o g j ∧ (o g j).idxOf i < (o g j).idxOf k) ∧
    ∀ t, 1 ≤ t → t ≤ (o g j).length →
      ∃ A : Finset (Fin g.1.2.1.val), A.card ≤ 2 * t ∧
        (∀ i ∈ A, i ∈ o g j) ∧ (∀ i ∈ (o g j).take t, i ∈ A) ∧
        ∀ i ∈ A, ∀ k ∈ A, Relation.ReflTransGen
          (fun a b => a ∈ A ∧ b ∈ A ∧ occurrenceAdjacent d g a b) i k

def PrefixOrder.occurs (o : PrefixOrder d) (t : ℕ) (j : J) (g : d.Word) : Prop :=
  1 ≤ t ∧ ∃ i, (o g j)[t - 1]? = some i ∧ (g.attempt i).1 = j

def PrefixOrder.before (o : PrefixOrder d) (t : ℕ) (j : J)
    (z : State X Y n × d.Word) : State X Y n :=
  runState z.1 (((o z.2 j).take (t - 1)).map z.2.attempt)

def PrefixOrder.after (o : PrefixOrder d) (t : ℕ) (j : J)
    (z : State X Y n × d.Word) : State X Y n :=
  runState z.1 (((o z.2 j).take t).map z.2.attempt)

def PrefixOrder.pair (o : PrefixOrder d) (t : ℕ) (j : J)
    (z : State X Y n × d.Word) : Config X n × Config X n :=
  ((o.before d t j z).1, (o.after d t j z).1)

def PrefixOrder.path (o : PrefixOrder d) (t : ℕ) (j : J) (s : ℝ)
    (z : State X Y n × d.Word) : Config X n :=
  match (o z.2 j)[t - 1]? with
  | none => (o.before d t j z).1
  | some i => match (z.2.attempt i).2 with
    | none => (o.before d t j z).1
    | some mark => ((d.rules (z.2.attempt i).1).path mark s (o.before d t j z)).1

def PrefixOrder.pairLaw (o : PrefixOrder d) (F : Finset (J × ℕ)) (t : ℕ) (j : J) :
    Measure (Config X n × Config X n) :=
  ((d.runLaw F).restrict {z | o.occurs d t j z.2}).map (o.pair d t j)

def PrefixOrder.pathLaw (o : PrefixOrder d) (F : Finset (J × ℕ)) (t : ℕ) (j : J)
    (s : ℝ) : Measure (Config X n) :=
  ((d.runLaw F).restrict {z | o.occurs d t j z.2}).map (o.path d t j s)

/-- A single finite measure decomposition, with both endpoint dominations. -/
def PairDomination (μ : Measure (Config X n × Config X n))
    (ν : Finset X → Measure (Config X n)) (M : ℝ) : Prop :=
  ∃ k : ℕ, ∃ (η : Fin k → Measure (Config X n × Config X n))
    (m : Fin k → ℝ≥0) (Dminus Dplus : Fin k → Finset X),
    μ = Measure.sum η ∧ (∑ i, (m i : ℝ)) ≤ M ∧
    ∀ i, (η i).map Prod.fst ≤ (m i : ℝ≥0∞) • ν (Dminus i) ∧
      (η i).map Prod.snd ≤ (m i : ℝ≥0∞) • ν (Dplus i)

def PathDomination (μ : Measure (Config X n))
    (ν : Finset X → Measure (Config X n)) (M : ℝ) : Prop :=
  ∃ k : ℕ, ∃ (η : Fin k → Measure (Config X n))
    (m : Fin k → ℝ≥0) (D : Fin k → Finset X),
    μ = Measure.sum η ∧ (∑ i, (m i : ℝ)) ≤ M ∧
    ∀ i, η i ≤ (m i : ℝ≥0∞) • ν (D i)


/-- Fixed original attempt indices, in the selected order. -/
abbrev Request (t : ℕ) := Fin t → J × ℕ

abbrev TaggedMark := Σ j : J, Unit ⊕ (d.rules j).Mark

def StepData.readRequest (q : J × ℕ) (g : d.Word) : TaggedMark d :=
  match (List.finRange g.1.2.1.val).find? (fun i => d.index g i = q) with
  | none => ⟨q.1, Sum.inl ()⟩
  | some i => ⟨(g.1.2.2 i).1, g.2.2 i⟩

def StepData.requested {t : ℕ} (q : Request (J := J) t) (g : d.Word) : Prop :=
  ∀ i, ∃ k : Fin g.1.2.1.val, d.index g k = q i ∧ (g.attempt k).2.isSome

def StepData.requestReference {t : ℕ} (q : Request (J := J) t) :
    Measure (Fin t → TaggedMark d) :=
  Measure.pi fun i => (d.rules (q i).1).reference.map
    (fun mark => ⟨(q i).1, Sum.inr mark⟩)

def StepData.requestLaw {t : ℕ} (F : Finset (J × ℕ)) (q : Request (J := J) t) :
    Measure (State X Y n × (Fin t → TaggedMark d)) :=
  ((d.runLaw F).restrict {z | d.requested q z.2}).map
    (fun z => (z.1, fun i => d.readRequest (q i) z.2))

end
end SigmaModel.Hist


