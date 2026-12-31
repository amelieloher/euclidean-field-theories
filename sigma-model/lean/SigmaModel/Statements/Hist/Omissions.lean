module

public import SigmaModel.Defs.Hist.Omissions

/-!
# p.cpt.omit (P2:L1894–1914)

Deleting a last-test factor means imposing that success before sampling.
The exact finite sum identity holds also at zero pass probabilities.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

/-- u.hist.cutoffs, p.cpt.omit, P2:L1910–1914. The assignment bound covers
all reached indices; earlier imposed successes are excluded by the event. -/
def HistoryForcedLast.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ K : ℕ, (∀ j, 1 + C * ∑ k ∈ neighbours d.rules j,
      ((d.rules k).moving.card : ℝ) ≤ K) →
    ∀ (L : Finset J) (E : Set (State X Y n)), MeasurableSet E →
      d.omittedJoint L E =
        Measure.sum (fun a : L → Fin K => d.forcedJoint (forcedIndices a) E) ∧
      ∀ F : Finset (J × ℕ),
        d.forcedJoint F E ≤ (d.runLaw F).map (fun z => z.2.finish z.1) ∧
        d.restoredFine (d.forcedJoint F E) ≤ d.input.map Prod.fst

/-- p.cpt.omit/noisy, P2:L1895–1899, L1904–1914.
L are cutoff labels, B the reserved bond labels. Their product is small on
the omission event by CompactReservedBonds, including at cutoff zeros. -/
def HistorySiteOmission.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath cReserve Com : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath → 0 < cReserve → 0 < Com →
    ∃ c b₀ : ℝ, 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ m : ℕ, ∀ L B : Finset J, Disjoint L B → ((L ∪ B).card : ℝ) ≤ Com * m →
    ∀ E : Set (State X Y n), MeasurableSet E → (m = 0 → E = Set.univ) →
      (∀ r ∈ E ∩ d.output,
        (∏ j ∈ B, (d.rules j).pass r) ≤ Real.exp (-cReserve * d.b * m)) →
      (∀ G : State X Y n × d.Collection → ℝ≥0∞, Measurable G →
        (∫⁻ z, G z ∂d.omittedJoint L E) ≤
          ENNReal.ofReal (Real.exp (-c * d.b * m)) *
            ⨆ F : Finset (J × ℕ), ∫⁻ z, G (z.2.finish z.1) ∂d.runLaw F) ∧
      d.restoredFine (d.omittedJoint L E) ≤
        ENNReal.ofReal (Real.exp (-c * d.b * m)) • d.input.map Prod.fst ∧
      (m = 0 → d.omittedJoint L E =
        (d.runLaw ∅).map (fun z => z.2.finish z.1) ∧
        d.restoredFine (d.omittedJoint L E) = d.input.map Prod.fst)

/-- p.cpt.omit/final, P2:L1900–1901, L1910–1914.
Only a polynomial count of indices remains, one for each omitted bond. -/
def HistoryFinalOmission.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ (B : ℝ) (Q : ℕ) (b₀ : ℝ), 0 < B ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ L : Finset J,
      (∀ G : State X Y n × d.Collection → ℝ≥0∞, Measurable G →
        (∫⁻ z, G z ∂d.omittedJoint L Set.univ) ≤
          ENNReal.ofReal (logarithmic B Q d.b ^ L.card) *
            ⨆ F : Finset (J × ℕ), ∫⁻ z, G (z.2.finish z.1) ∂d.runLaw F) ∧
      d.restoredFine (d.omittedJoint L Set.univ) ≤
        ENNReal.ofReal (logarithmic B Q d.b ^ L.card) • d.input.map Prod.fst ∧
      (L = ∅ → d.omittedJoint L Set.univ =
        (d.runLaw ∅).map (fun z => z.2.finish z.1) ∧
        d.restoredFine (d.omittedJoint L Set.univ) = d.input.map Prod.fst)

end SigmaModel

