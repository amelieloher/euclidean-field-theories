module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Independence.Basic

/-! # Disjoint occurrence with designated coordinate sets -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZ.Foundations

/-- Reimer's inequality on the cube with the uniform measure (Reimer 2000, the combinatorial input
of Goldstein–Rinott in Step 3 of the proof of Lemma 11.8). For arbitrary sets `A`, `B` of points of
`{0,1}ⁿ`, the points at which some set `S` of coordinates forces membership of `A` and the
complement of `S` forces membership of `B` are at most as many as the points of `A` whose opposite
point lies in `B`. No monotonicity is assumed. Two disjoint certificates `S`, `L` are the case `S`,
`Sᶜ`, since a larger certificate also forces membership.

Proof by linear algebra: C. Borgs, J. Chayes, D. Randall, *The van den Berg–Kesten–Reimer
inequality: a review* (1999), sections 4 and 5. -/
def ReimerCube.Stmt : Prop :=
  ∀ (n : ℕ) (A B : Set (Fin n → Bool)),
    {x : Fin n → Bool | ∃ S : Set (Fin n), (∀ y, (∀ i ∈ S, y i = x i) → y ∈ A) ∧
      ∀ y, (∀ i ∉ S, y i = x i) → y ∈ B}.ncard ≤ {x | x ∈ A ∧ (fun i => !x i) ∈ B}.ncard

/-- Fixed-certificate indicator case of Goldstein–Rinott, used in Lemma 11.8
(Step 3 of the proof of Lemma 11.8): the probability that two separated chains have
large restricted sums is at most the square of the probability of one large restricted sum.

The independent coordinates are their σ-fields on the original probability space, and each
event is measurable in the supremum of its designated coordinate σ-fields. The two event
indices may agree when their designated set is empty. This agrees with the indicator form
of the inequality, since an event determined by no coordinates is either empty or universal. -/
def DisjointEventsSquare.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ι J : Type) [Finite ι] [Finite J] (m : ι → MeasurableSpace Ω),
    (∀ i, m i ≤ mΩ) → iIndep m P →
    ∀ (S : J → Finset ι) (A : J → Set Ω),
      (∀ j, MeasurableSet[⨆ i : S j, m i] (A j)) →
      P {ω | ∃ j k, Disjoint (S j) (S k) ∧ ω ∈ A j ∧ ω ∈ A k} ≤
        (P (⋃ j, A j)) ^ (2 : ℕ)

end KPZ.Foundations
