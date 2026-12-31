module

public import SigmaModel.Defs.Hist.Prefix

/-!
# l.hist.prefix (P2:L1920–1963)

The order uses the occurrence DAG. Domination of selected marks is in the
original attempt order, with all other draws integrated out before commuting
maps. Both endpoint marginals must use the same finite measure partition.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal NNReal

namespace SigmaModel

/-- u.hist.prefixorder, P2:L1931–1937. The finite order is measurable, preserves
all inputs on the failure patches, and has the small connected enclosure.
The same order is used for every prefix, fraction and imposed success list. -/
def HistoryPrefixOrder.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∃ o : PrefixOrder d, PrefixOrder.Good d o ∧
      (∀ t j, MeasurableSet {z : State X Y n × d.Word | o.occurs d t j z.2}) ∧
      (∀ t j, Measurable (o.pair d t j)) ∧
      (∀ t j, Measurable (fun z : ℝ × (State X Y n × d.Word) => o.path d t j z.1 z.2)) ∧
      ∀ r ∈ d.inputSupport, ∀ g : d.Word, g.Valid → g.1.1 = Finset.univ →
        SupportedWord r g.attempts → ∀ j,
        SupportedWord r ((o g j).map g.attempt) ∧
        ∀ i : Fin (o g j).length,
          d.Agree (d.rules (g.attempt ((o g j).get i)).1).patch
            (runState r (((o g j).take i.val).map g.attempt))
            (runState r (g.attempts.take ((o g j).get i).val))

/-- u.hist.prefixmeasure, repair of P2:L1947. Fix the per-label attempt indices
before drawing marks. The factor C^t bounds their joint, unconditional failure
densities; the other transitions have total mass at most one. -/
def HistorySelectedMarks.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ t : ℕ, ∀ F : Finset (J × ℕ), ∀ q : Request (J := J) t,
      Function.Injective q →
      MeasurableSet {z : State X Y n × d.Word | d.requested q z.2} ∧
      Measurable (fun z : State X Y n × d.Word =>
        (z.1, fun i => d.readRequest (q i) z.2)) ∧
      d.requestLaw F q ≤ ENNReal.ofReal (C ^ t) • (d.input.prod (d.requestReference q))

/-- l.hist.prefix/ends, P2:L1920–1924, L1939–1963.
The enlarged fine-input domain contains the running projection. The measures
on the right have exactly the omission indicators and the input normalizer. -/
def HistoryPrefixEndpoints.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ o : PrefixOrder d, PrefixOrder.Good d o →
      (∀ t j, MeasurableSet {z : State X Y n × d.Word | o.occurs d t j z.2}) →
      (∀ t j, Measurable (o.pair d t j)) →
    ∀ U : Set (Config X n), MeasurableSet U → Prod.fst '' d.running ⊆ U →
    ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j,
      PairDomination (o.pairLaw d F t j) (d.omittedInputOn U)
        (B * Real.exp (-c * d.b * (t - 1 : ℕ)))

/-- l.hist.prefix/path, P2:L1925–1926, L1949–1963.
The path flag is available at the initial step in all dimensions and at
subsequent steps when n ≥ 4. The whole family is jointly measurable in s. -/
def HistoryPrefixPaths.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    d.hasPaths = true →
    ∀ o : PrefixOrder d, PrefixOrder.Good d o →
      (∀ t j, MeasurableSet {z : State X Y n × d.Word | o.occurs d t j z.2}) →
      (∀ t j, Measurable (fun z : ℝ × (State X Y n × d.Word) => o.path d t j z.1 z.2)) →
    ∀ U : Set (Config X n), MeasurableSet U → Prod.fst '' d.running ⊆ U →
    ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j s, 0 ≤ s → s ≤ 1 →
      PathDomination (o.pathLaw d F t j s) (d.omittedInputOn U)
        (B * Real.exp (-c * d.b * (t - 1 : ℕ) - c * d.b * s ^ 2))


/-- l.hist.prefix, P2:L1920–1926. One order serves the pair and every path
fraction, with common uniform constants. -/
def HistoryPrefixResult.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∃ o : PrefixOrder d, PrefixOrder.Good d o ∧
      (∀ t j, MeasurableSet {z : State X Y n × d.Word | o.occurs d t j z.2}) ∧
      (∀ t j, Measurable (o.pair d t j)) ∧
      (∀ t j, Measurable (fun z : ℝ × (State X Y n × d.Word) => o.path d t j z.1 z.2)) ∧
      (∀ r ∈ d.inputSupport, ∀ g : d.Word, g.Valid → g.1.1 = Finset.univ →
        SupportedWord r g.attempts → ∀ j,
        SupportedWord r ((o g j).map g.attempt) ∧
        ∀ i : Fin (o g j).length,
          d.Agree (d.rules (g.attempt ((o g j).get i)).1).patch
            (runState r (((o g j).take i.val).map g.attempt))
            (runState r (g.attempts.take ((o g j).get i).val))) ∧
    ∀ U : Set (Config X n), MeasurableSet U → Prod.fst '' d.running ⊆ U →
    ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j,
      PairDomination (o.pairLaw d F t j) (d.omittedInputOn U)
        (B * Real.exp (-c * d.b * (t - 1 : ℕ))) ∧
      (d.hasPaths = true → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        PathDomination (o.pathLaw d F t j s) (d.omittedInputOn U)
          (B * Real.exp (-c * d.b * (t - 1 : ℕ) - c * d.b * s ^ 2)))


/-- The admissible pair support and spatially localized path speed used
at P2:L3626–3637 and L3719. This is a pointwise property on occurrence. -/
def HistoryPrefixMotion.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ o : PrefixOrder d, PrefixOrder.Good d o →
    ∀ t j (z : State X Y n × d.Word), o.occurs d t j z.2 →
      (∀ x, d.block x ∉ (d.rules j).moving →
        (o.pair d t j z).1 x = (o.pair d t j z).2 x) ∧
      (d.hasPaths = true →
        ∀ s s' : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 → ∀ x,
          ‖(o.path d t j s z x : Amb n) - (o.path d t j s' z x : Amb n)‖ ≤
            C * |s - s'| ∧
          (d.block x ∉ (d.rules j).moving → o.path d t j s z x = (o.pair d t j z).1 x))

end SigmaModel



