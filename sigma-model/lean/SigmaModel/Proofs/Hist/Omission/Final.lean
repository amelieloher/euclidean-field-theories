module

public import SigmaModel.Proofs.Hist.Omission.Count
public import SigmaModel.Proofs.Hist.Omission.Split

/-!
# `HistoryFinalOmission` (p.cpt.omit/final, P2:L1900–1901, L1910–1914)

Each omitted bond is imposed by one forced index, so the cost is `K ^ |L|` with `K`
polylogarithmic. The statements `HistoryForcedLast` and `HistoryJointLaw` enter as
hypotheses.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryFinalOmission

/-- `HistoryFinalOmission` from the forced last successes and the joint law. -/
theorem _root_.SigmaModel.HistoryFinalOmission.proof_of (hForced : HistoryForcedLast.Stmt)
    (hJoint : HistoryJointLaw.Stmt) : HistoryFinalOmission.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath
  refine ⟨84 * C ^ 5, 2 * P, 1, by positivity, le_rfl, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d _ hd hs L
  obtain ⟨K, -, hKle, hK⟩ := HistorySiteOmission.exists_index_bound hd
  obtain ⟨hint, hfine⟩ := HistorySiteOmission.forced_bounds hForced hn hC hc₀ hcPath hR hd hs
    hK L MeasurableSet.univ
  have hconst : (K : ℝ≥0∞) ^ L.card ≤
      ENNReal.ofReal (logarithmic (84 * C ^ 5) (2 * P) d.b ^ L.card) := by
    rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hKle _)
  refine ⟨fun G hG => (hint G hG).trans (mul_le_mul_left hconst _), hfine.trans ?_, ?_⟩
  · refine Measure.le_iff.mpr fun A _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hconst _
  · rintro rfl
    exact HistorySiteOmission.empty_omission hJoint hn hC hc₀ hcPath hR hd hs

end SigmaModel.HistoryFinalOmission
