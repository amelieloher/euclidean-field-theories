module

public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Statements.Hist.Inverse
import SigmaModel.Proofs.Grad.HistoryCoupling.Undo
import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# Undoing the initial cutoff rarely moves a spin, P2:L4854–4855

`l.hist.inverse` (the first moment of the history at a site) gives a bound `B e^{-c b}` for the
probability that the pointwise reverse kernel of the initial change moves a given spin. The bound
holds at every output field, so it applies to reverse runs from arbitrary starting laws.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.CalScalarRelativeTail

/-- At every output field of the initial change, the reverse kernel moves a given spin with
probability at most `B e^{-c b}`. -/
theorem initial_move (n : ℕ) (hn : 3 ≤ n) (α : ℝ) (hα : 0 < α) (C : ℝ) (P : ℕ)
    (c₀ cPath : ℝ) (sStar : ℕ) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
    ∀ (d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n) (t : Tests), b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
      InitialStep d t →
    ∀ (q : Config (Site R R) n) (x : Site R R),
      (d.weights ∅).reverse (spinState q) {q' | q' x ≠ q x} ≤
        ENNReal.ofReal (B * Real.exp (-c * d.b)) := by
  obtain ⟨B, c, b₀, hB, hc, hb₀, hmom⟩ :=
    HistoryMoments.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP 1 le_rfl
  refine ⟨B, c, b₀, hB, hc, hb₀, ?_⟩
  intro R hR _ _ d t hb hp hsm hin hstep q x
  have hr : spinState q ∈ d.chart := by
    rw [hstep.2.2.1]
    exact Set.mem_univ _
  have hN := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR _ _ _ d hp hsm ∅
    MeasurableSet.empty
  obtain ⟨-, -, -, hundo, -, hall⟩ := hN
  obtain ⟨-, -, hprob, hact⟩ := hall (spinState q) hr
  have := hprob
  have hm : Measurable ((d.weights ∅).undo (spinState q)) := hundo.of_uncurry_left
  have hset : MeasurableSet {q' : Config (Site R R) n | q' x ≠ q x} :=
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const).compl
  have hmove := GradHistoryCoupling.measure_moved_le hp (spinState q) hact x
  have hbound := hmom R hR _ _ _ d hb hp hsm hin ∅ MeasurableSet.empty (spinState q) hr
    (d.block x)
  refine le_trans (le_of_eq ?_) (hmove.trans (ENNReal.ofReal_le_ofReal hbound))
  exact Measure.map_apply hm hset

end SigmaModel.CalScalarRelativeTail
