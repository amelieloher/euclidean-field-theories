module

public import SigmaModel.Statements.FieldLimit.Increments
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Uniform enlargement of the observation length in FieldIncrementValues, L8139–L8142. -/

public section

namespace SigmaModel.FieldIncrementValuesAux

open Real

/-- A grid power above a positive length, with at most one factor of overshoot. -/
theorem exists_grid_power {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : 1 < x) :
    ∃ k : ℕ, 1 ≤ k ∧ x ≤ (L : ℝ) ^ k ∧ (L : ℝ) ^ k ≤ L * x := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hl := log_pos hL'
  let k := ⌈log x / log L⌉₊
  have hk := Nat.le_ceil (log x / log L)
  have hk' := Nat.ceil_lt_add_one (div_nonneg (log_pos hx).le hl.le)
  refine ⟨k, ?_, ?_, ?_⟩
  · by_contra h
    have hz : k = 0 := by omega
    change log x / log L ≤ (k : ℝ) at hk
    rw [hz, Nat.cast_zero] at hk
    exact (div_pos (log_pos hx) hl).not_ge hk
  · apply (strictMonoOn_log.le_iff_le (show x ∈ Set.Ioi 0 from zero_lt_one.trans hx)
      (show (L : ℝ) ^ k ∈ Set.Ioi 0 from pow_pos (by linarith) _)).mp
    rw [log_pow]
    exact (div_le_iff₀ hl).mp hk
  · apply (strictMonoOn_log.le_iff_le (show (L : ℝ) ^ k ∈ Set.Ioi 0 from
      pow_pos (by linarith) _) (show (L : ℝ) * x ∈ Set.Ioi 0 from
      mul_pos (by linarith) (by linarith))).mp
    rw [log_pow, log_mul (by linarith : (L : ℝ) ≠ 0) (by linarith : x ≠ 0)]
    have h := (lt_div_iff₀ hl).mp (show (k : ℝ) - 1 < log x / log L by linarith)
    linarith

/-- Enlarging the length by a bounded factor still leaves a prescribed stiffness. -/
theorem remaining_enlarge {n : ℕ} (hn : 3 ≤ n) {D H : ℝ} (hD : 1 ≤ D) (hH : 1 ≤ H) :
    ∃ M : ℝ, H ≤ M ∧ ∀ β r B r' : ℝ, M ≤ B → IsRemaining n β r B →
    r ≤ r' → r' ≤ D * r → ∃ B', H ≤ B' ∧ B' ≤ B ∧ IsRemaining n β r' B' := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) - 2 := by linarith
  have hbase : (2 * π)⁻¹ ≤ H := by
    have hp : 1 ≤ 2 * π := by linarith [pi_gt_three]
    exact (inv_le_one_of_one_le₀ hp).trans hH
  let M := max H (( (logLength n H + log D) * ((n : ℝ) - 2) + 1) / (2 * π - 1))
  refine ⟨M, le_max_left _ _, ?_⟩
  intro β r B r' hB hr hrr hrD
  have hBH : H ≤ B := (le_max_left _ _).trans hB
  have hBp : 0 < B := by linarith
  have hD' : 0 < D := by linarith
  have hr' : 0 < r := by linarith [hr.1]
  have hlog : logLength n H + log D ≤ logLength n B := by
    have h := (le_max_right _ _).trans hB
    have h1 := (div_le_iff₀ (show 0 < 2 * π - 1 by linarith [pi_gt_three])).mp h
    unfold logLength at ⊢
    apply (le_div_iff₀ hn').mpr
    have h2 := Real.log_le_sub_one_of_pos hBp
    change (logLength n H + log D) * ((n : ℝ) - 2) + 1 ≤ B * (2 * π - 1) at h1
    unfold logLength at h1
    nlinarith
  have hr'1 : 1 ≤ r' := hr.1.trans hrr
  have hlogr := log_le_log hr' hrr
  have hlogr' := log_le_log (zero_lt_one.trans_le hr'1) hrD
  rw [log_mul hD'.ne' hr'.ne'] at hlogr'
  have hlower : logLength n H ≤ logLength n β - log r' := by linarith [hr.2.2.2]
  obtain ⟨B', hB'⟩ := exists_isRemaining hn hr'1 hr.2.1
    (((logLength_strictMonoOn hn).monotoneOn (le_refl _) hbase hbase).trans hlower)
  have hHB' := ((logLength_strictMonoOn hn).le_iff_le hbase hB'.2.2.1).mp
    (hB'.2.2.2 ▸ hlower)
  have hB'B := ((logLength_strictMonoOn hn).le_iff_le hB'.2.2.1 hr.2.2.1).mp
    (by rw [hB'.2.2.2, hr.2.2.2]; linarith)
  exact ⟨B', hHB', hB'B, hB'⟩

/-- All the remaining strengths through a grid power are available on the increasing branch. -/
theorem remaining_grid {n L k : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β B : ℝ} (hB : IsRemaining n β ((L : ℝ) ^ k) B) :
    ∃ S : ℕ → ℝ, S 0 = β ∧ S k = B ∧
      ∀ i ≤ k, IsRemaining n β ((L : ℝ) ^ i) (S i) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have he (i : ℕ) (hi : i ≤ k) : ∃ b, IsRemaining n β ((L : ℝ) ^ i) b := by
    apply exists_isRemaining hn (one_le_pow₀ hL') hB.2.1
    have h := log_le_log (pow_pos (by linarith : 0 < (L : ℝ)) _)
      (pow_le_pow_right₀ hL' hi)
    have hl := (logLength_strictMonoOn hn).monotoneOn (le_refl _) hB.2.2.1 hB.2.2.1
    linarith [hB.2.2.2]
  classical
  let S (i : ℕ) := if hi : i ≤ k then (he i hi).choose else β
  have hS (i : ℕ) (hi : i ≤ k) : IsRemaining n β ((L : ℝ) ^ i) (S i) := by
    simpa only [S, dite_eq_left hi] using (he i hi).choose_spec
  refine ⟨S, ?_, isRemaining_unique hn (hS k le_rfl) hB, hS⟩
  apply isRemaining_unique hn (hS 0 (Nat.zero_le _))
  simp only [pow_zero, IsRemaining, le_refl, hB.2.1, log_one, sub_zero, and_self]

/-- At the enlarged observation length the chosen grid level is available. -/
theorem fieldLevel_le_grid {L k : ℕ} (hL : 2 ≤ L) {B : ℝ} (hB : 1 ≤ B) :
    fieldLevel L ((L : ℝ) ^ k) B ≤ k := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hpos := pow_pos (show 0 < (L : ℝ) by linarith) k
  have hm : 1 ≤ fieldMin ((L : ℝ) ^ k) B :=
    le_min (one_le_pow₀ hL'.le) (one_le_rpow hB (by norm_num))
  unfold fieldLevel
  apply Nat.floor_le_of_le
  apply (div_le_iff₀ (log_pos hL')).mpr
  rw [← log_pow]
  exact log_le_log (div_pos hpos (by linarith)) (div_le_self hpos.le hm)

/-- The ratio in the refinement estimate grows at most as a square root of depth. -/
theorem refinement_ratio {n L k i : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β : ℝ} {S : ℕ → ℝ} (hS : ∀ j ≤ k, IsRemaining n β ((L : ℝ) ^ j) (S j))
    (hB : 1 ≤ S k) (hi : i ≤ k) :
    (S i / S k) ^ (((n : ℝ) - 2)⁻¹ / 2) ≤
      Real.sqrt (1 + 2 * stiffGamma n L) * Real.sqrt (1 + (k - i : ℕ)) := by
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  have hgap := (SpinPredictionBounds.remaining_spacing hn hL
    (hS i hi) (hS k le_rfl) hi hB).2
  have hanti := SpinPredictionBounds.remaining_anti hn hL (hS i hi) (hS k le_rfl) hi
  have hpos : 0 < S k := by linarith
  have hratio : 1 ≤ S i / S k := (le_div_iff₀ hpos).mpr (by simpa)
  have hbound : S i / S k ≤ 1 + 2 * stiffGamma n L * (k - i : ℕ) := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hB)
      (show 0 ≤ 2 * stiffGamma n L * (k - i : ℕ) by positivity)]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : ((n : ℝ) - 2)⁻¹ / 2 ≤ 1 / 2 := by
    have h := inv_le_one_of_one_le₀ (show 1 ≤ (n : ℝ) - 2 by linarith)
    linarith
  calc
    _ ≤ (S i / S k) ^ (1 / 2 : ℝ) := rpow_le_rpow_of_exponent_le hratio hexp
    _ ≤ Real.sqrt ((1 + 2 * stiffGamma n L) * (1 + (k - i : ℕ))) := by
      rw [← sqrt_eq_rpow]
      apply sqrt_le_sqrt
      linarith only [hbound, Nat.cast_nonneg (α := ℝ) (k-i), hγ]
    _ = _ := sqrt_mul (by positivity) _

end SigmaModel.FieldIncrementValuesAux
