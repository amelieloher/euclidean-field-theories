module

public import SigmaModel.Defs.Scales

/-! Interpolation of the remaining stiffness, used in MobWaveScales (L254–L270, L5485). -/

public section

namespace SigmaModel.MobWaveScaleBounds

/-- The remaining stiffness exists at every shorter length at least one, and
is at least the stiffness at the given length. -/
theorem remaining_at_shorter_length {n : ℕ} (hn : 3 ≤ n) {β r w B : ℝ}
    (hB : IsRemaining n β w B) (hr : 1 ≤ r) (hrw : r ≤ w) :
    ∃ B', IsRemaining n β r B' ∧ B ≤ B' := by
  have hmono := logLength_strictMonoOn hn
  have hlog := Real.log_le_log (zero_lt_one.trans_le hr) hrw
  have hlow : logLength n B ≤ logLength n β - Real.log r := by
    linarith only [hlog, hB.2.2.2]
  have hmin := hmono.monotoneOn (le_refl _) hB.2.2.1 hB.2.2.1
  obtain ⟨B', hB'⟩ := exists_isRemaining hn hr hB.2.1 (hmin.trans hlow)
  refine ⟨B', hB', (hmono.le_iff_le hB.2.2.1 hB'.2.2.1).1 ?_⟩
  rwa [hB'.2.2.2]

end SigmaModel.MobWaveScaleBounds
