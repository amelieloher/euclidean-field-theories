module

public import SigmaModel.Statements.Cal.Failures

/-!
# Division of `CalFailureCount`, P2:L4617–4632
A run in which all labels of I fail contains the failed attempts of the components, for adjacency
of labels at distance two, which meet I. They are recorded by labels and attempt indices in an
order compatible with time. `CalTraceMass` bounds the probability of one record and
`CalTraceCover` the number of records.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Compact Hist

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- The complete runs, with positive factors at the start and at every attempt, in which the
requested attempts q fail and form a selection closed under earlier failures at adjacent labels
and listed in an order compatible with time. -/
def Cal.traceEvent (d : StepData X Y (Site R R) J n) (F : Finset (J × ℕ)) {t : ℕ}
    (q : Request (J := J) t) : Set (State X Y n × d.Word) :=
  {z | (0 < d.inWeight z.1 ∧ (z.2.Valid ∧ z.2.1.1 = Finset.univ) ∧
      0 < d.forwardDensity F z.1 z.2) ∧
    ∃ sel : List (Fin z.2.1.2.1.val), sel.Nodup ∧
      (∀ i ∈ sel, (z.2.attempt i).2.isSome = true) ∧
      (∀ i k, k ∈ sel → (z.2.attempt i).2.isSome = true → i < k →
        squareAdjacent d.rules (z.2.attempt i).1 (z.2.attempt k).1 →
          i ∈ sel ∧ sel.idxOf i < sel.idxOf k) ∧
      sel.map (d.index z.2) = List.ofFn q}

/-- The probability of one record of t failed attempts. The marks have density at most C^t
(`HistorySelectedMarks`), the recorded moves lower the energy by c₀ t, the inverse Jacobians cost
C^t, and the masses with omitted cutoffs are at most one. The imposed successes F are arbitrary.
P2:L4626–4631. -/
def CalTraceMass.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ c b₀ : ℝ, 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Cal.OmissionMass d →
    ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ q : Request (J := J) t,
      d.runLaw F (Cal.traceEvent d F q) ≤ ENNReal.ofReal (Real.exp (-c*d.b*t))

/-- The number of records. The labels of a record form components which all meet I, every label
fails a bounded number of times, and orders which differ by commuting attempts are represented
once. A statement on single words, without probability. P2:L4618–4625. -/
def CalTraceCover.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ K : ℕ,
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n,
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ (F : Finset (J × ℕ)) (I : Finset J), I.Nonempty →
      ∃ Q : ∀ t : ℕ, Finset (Request (J := J) t),
        (∀ t, ((Q t).card : ℝ) ≤ Real.exp (K*(1+Real.log d.b)^K*t)) ∧
        ∀ z : State X Y n × d.Word, 0 < d.inWeight z.1 → z.2.Valid → z.2.1.1 = Finset.univ →
          0 < d.forwardDensity F z.1 z.2 → I ⊆ z.2.1.failures →
          ∃ t, I.card ≤ t ∧ ∃ q ∈ Q t, z ∈ Cal.traceEvent d F q

end
end SigmaModel
