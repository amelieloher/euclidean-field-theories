module

public import KPZ.Defs.TrialOperators
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! The interval units in Lemma 6.6, Step 1, and their logarithmic bounds. -/

open scoped ENNReal

namespace KPZ.OneStep

private theorem schedule_bounds {l : ℝ≥0∞} (hl : 1 ≤ l.toReal)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    1 ≤ smoothingSchedule l T i ∧ smoothingSchedule l T i ≤ (2 : ℝ) ^ (i + 1) := by
  induction i with
  | zero =>
    rw [smoothingSchedule]
    constructor <;> norm_num <;> linarith [hT.1, hT.2]
  | succ i ih =>
    rw [smoothingSchedule, show i.succ + 1 = (i + 1) + 1 by omega, pow_succ (2 : ℝ) (i+1)]
    have hL : 1 ≤ l.toReal ^ 2 := one_le_pow₀ hl
    have hmin : 1 ≤ min (smoothingSchedule l T i) (l.toReal ^ 2) := le_min ih.1 hL
    have hle := min_le_left (smoothingSchedule l T i) (l.toReal ^ 2)
    constructor <;> linarith [ih.1, ih.2]

public theorem schedule_units {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {N i : ℕ} (hi : i < N) :
    let s := smoothingSchedule l T i
    let δ := smoothingSchedule l T (i+1) - s
    let scale := Real.sqrt δ
    let l' := ENNReal.ofReal (l.toReal / scale)
    1 ≤ scale ∧ scale ≤ l.toReal ∧ scale ≤ (2 : ℝ) ^ N ∧
      1 ≤ l' ∧ l' < ⊤ ∧ (s / δ = 1 ∨ l' = 1 ∧ 1 ≤ s / δ) := by
  have hL : 1 ≤ l.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
  obtain ⟨hs, hs₂⟩ := schedule_bounds hL hT i
  dsimp only
  rw [smoothingSchedule, add_sub_cancel_left]
  let s := smoothingSchedule l T i
  let δ := min s (l.toReal ^ 2)
  change 1 ≤ Real.sqrt δ ∧ Real.sqrt δ ≤ l.toReal ∧
    Real.sqrt δ ≤ (2 : ℝ) ^ N ∧ 1 ≤ ENNReal.ofReal (l.toReal / Real.sqrt δ) ∧
    ENNReal.ofReal (l.toReal / Real.sqrt δ) < ⊤ ∧
    (s / δ = 1 ∨ ENNReal.ofReal (l.toReal / Real.sqrt δ) = 1 ∧ 1 ≤ s / δ)
  have hδ : 1 ≤ δ := le_min hs (one_le_pow₀ hL)
  have hδ₀ : 0 < δ := zero_lt_one.trans_le hδ
  have ha : 1 ≤ Real.sqrt δ := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ
  have ha₀ : 0 < Real.sqrt δ := zero_lt_one.trans_le ha
  have hal : Real.sqrt δ ≤ l.toReal := by
    rw [← Real.sqrt_sq (zero_le_one.trans hL)]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have hδ₂ : δ ≤ (2 : ℝ) ^ N :=
    (min_le_left _ _).trans (hs₂.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  refine ⟨ha, hal, ?_, ?_, ENNReal.ofReal_lt_top, ?_⟩
  · have hsq := Real.sq_sqrt hδ₀.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (Real.sqrt_nonneg δ), hsq, hδ₂]
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ha₀).2 (by simpa only [one_mul] using hal))
  · rcases le_total s (l.toReal ^ 2) with h | h
    · left
      dsimp only [δ]
      rw [min_eq_left h, div_self (zero_lt_one.trans_le hs).ne']
    · right
      dsimp only [δ]
      rw [min_eq_right h, Real.sqrt_sq (zero_le_one.trans hL),
        div_self (zero_lt_one.trans_le hL).ne', ENNReal.ofReal_one]
      exact ⟨rfl, (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using h)⟩

end KPZ.OneStep
