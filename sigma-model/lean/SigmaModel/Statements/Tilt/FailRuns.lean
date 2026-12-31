module

public import SigmaModel.Defs.Tilt.Recorded
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# l.tilt.fail for the recorded runs, P2:L5540–5580
`TiltFail` speaks of arbitrary measures. The statement below is the lemma of the paper for the
runs: the first run has the recorded form of `U_i`, the second is the recorded reference run,
and the two are coupled arbitrarily for every anchor. Only the records of the fresh
observations enter the event, so couplings of the records are taken.
-/

@[expose] public section

open MeasureTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- The chain exports the incoming history bounds with the constants of the rules
(owner Stiff; P2:L1968–1980, L2363–2379). The rates of `HistoryBirthRates` need them with the
same `C, P` as the rule properties. -/
def TiltReferenceIncoming.Stmt : Prop :=
  Cal.ForLargeRules fun r =>
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Cal.Reference D true), E.Valid r →
      StepsIncoming D r.Cmove r.Pmove r.α r.s₀

/-- l.tilt.fail (P2:L5540–5580) for the actual recorded runs. `A` is the set of anchors,
`prescr x l` the labels prescribed at step `l`, of cardinality `N l`, and `d` bounds the number
of other anchors whose prescription meets that of `x`. The entropy error is explicit; it tends
to zero for `|A| = h²` and entropy `o(h²)`. -/
def TiltFailRuns.Stmt : Prop :=
  Cal.ForLargeRules fun r =>
  ∃ H₀ c : ℝ, 1 ≤ H₀ ∧ 0 < c ∧
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
  ∀ E : Cal.Reference D true, E.Valid r →
  ∀ P : Measure (RecordedRun D), IsRecorded r E P →
  ∀ (i : Fin (s.J+1)) (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T],
    klDiv T E.P ≠ ∞ →
  ∀ (A : Type) [Fintype A] [DecidableEq A], 0 < Fintype.card A →
  ∀ (prescr : A → ∀ l : {l : Fin s.J // i ≤ l.castSucc},
      Finset (s.grid hs true l.val).TestLabel)
    (N : {l : Fin s.J // i ≤ l.castSucc} → ℕ) (d : ℕ),
    (∀ x l, (prescr x l).card = N l) →
    (∀ x, (Finset.univ.filter fun y : A =>
      x ≠ y ∧ ∃ l, (prescr x l ∩ prescr y l).Nonempty).card ≤ d) →
  ∀ π : A → Measure (RecordsFrom D i × RecordsFrom D i),
    (∀ x, Bg.IsCoupling ((recordedLift E P i T).map (recordsFrom D i))
      (P.map (recordsFrom D i)) (π x)) →
    (∑ x, (π x).real {z | ∀ l, prescr x l ⊆
        recordFailures D l.val (z.1 l) ∪ recordFailures D l.val (z.2 l)}) / Fintype.card A ≤
      Real.exp (-c * ∑ l, D.b l.val.val*N l) +
        2^(∑ l, N l)*Real.sqrt ((1+(d : ℝ))*(klDiv T E.P).toReal / Fintype.card A)

end SigmaModel
