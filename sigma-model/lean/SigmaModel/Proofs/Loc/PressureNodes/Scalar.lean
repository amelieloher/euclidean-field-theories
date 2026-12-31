module

public import SigmaModel.Defs.Loc.Pressure
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Loc.Difference.RatioBounds

/-! LocPressureNodes, quarter-power scale and uniform scalar errors (L3202–L3211). -/

public section

namespace SigmaModel.LocPressureNodes

open Real Filter

theorem quarter_sq {B : ℝ} (hB : 0 ≤ B) :
    (B ^ (1 / 4 : ℝ)) ^ 2 = sqrt B := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hB]
  norm_num

theorem quarter_le {B : ℝ} (hB : 1 ≤ B) : B ^ (1 / 4 : ℝ) ≤ B := by
  simpa only [rpow_one] using
    rpow_le_rpow_of_exponent_le hB (show (1 / 4 : ℝ) ≤ 1 by norm_num)

/-- Any fixed multiple of the twelfth logarithmic power fits inside the current side. -/
theorem eventually_quarter (J : ℝ) (hJ : 0 < J) :
    ∀ᶠ B : ℝ in atTop, J * log B ^ 12 ≤ B ^ (1 / 4 : ℝ) := by
  have h := LocScore.logPower_eventually_le 12 (a := 1 / 4) (ε := J⁻¹)
    (by norm_num) (by positivity)
  filter_upwards [h] with B hB
  rw [show (12 : ℝ) = (12 : ℕ) by norm_num, rpow_natCast] at hB
  exact (le_inv_mul_iff₀ hJ).1 hB

theorem strength_comparable {B b c : ℝ}
    (hB : 1 ≤ B) (hl : 1 ≤ log B) (hc : 0 ≤ c)
    (hgap : |b - B| ≤ c * log B)
    (hsmall : 2 * c * log B ^ 12 ≤ B ^ (1 / 4 : ℝ)) :
    B / 2 ≤ b ∧ b ≤ 2 * B := by
  have hpow : log B ≤ log B ^ 12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hl (show 1 ≤ (12 : ℕ) by decide)
  have h := (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * c by positivity)).trans
    (hsmall.trans (quarter_le hB))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hgap
  constructor <;> linarith

theorem scale_log_bounds {B b : ℝ} (hB : exp 2 ≤ B)
    (hb : B / 2 ≤ b ∧ b ≤ 2 * B) :
    1 ≤ log B ∧ 1 ≤ log b ∧ log b ≤ 2 * log B := by
  have hBp := (exp_pos 2).trans_le hB
  have hl : 1 ≤ log B := by
    have hh := log_le_log (exp_pos 2) hB
    rw [log_exp] at hh
    linarith
  have hb' : exp 1 ≤ b := by
    have hlogtwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    have hlog := log_le_log (half_pos hBp) hb.1
    rw [log_div hBp.ne' two_ne_zero] at hlog
    have hB₂ : 2 ≤ log B := by simpa using log_le_log (exp_pos 2) hB
    have hbpos := (half_pos hBp).trans_le hb.1
    exact (log_le_log_iff (exp_pos 1) hbpos).1 (by rw [log_exp]; linarith)
  have hblog : 1 ≤ log b := by simpa using log_le_log (exp_pos 1) hb'
  have hupper := log_le_log ((half_pos hBp).trans_le hb.1) hb.2
  rw [log_mul two_ne_zero hBp.ne'] at hupper
  have hlogtwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  exact ⟨hl, hblog, by linarith⟩

/-- The quarter-power mesh is within the small-volume pinning range. -/
theorem pin_side_limit {B b K : ℝ} (hB : exp 2 ≤ B) (hK : 1 ≤ K)
    (hb : B / 2 ≤ b ∧ b ≤ 2 * B)
    (hsmall : (4 * K * 2 ^ (12 : ℕ)) * log B ^ 12 ≤ B ^ (1 / 4 : ℝ)) :
    2 * K * B ^ (1 / 4 : ℝ) ≤ sqrt b * log b ^ (-12 : ℤ) := by
  have hBp := (exp_pos 2).trans_le hB
  have hbp := (half_pos hBp).trans_le hb.1
  obtain ⟨hl, hlb, hlogs⟩ := scale_log_bounds hB hb
  have hp := pow_le_pow_left₀ (show 0 ≤ log b by linarith) hlogs 12
  rw [mul_pow] at hp
  have hs : sqrt B / 2 ≤ sqrt b := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).1
    rw [div_pow, sq_sqrt hBp.le, sq_sqrt hbp.le]
    linarith [hb.1]
  let q := B ^ (1 / 4 : ℝ)
  have hq : 0 < q := rpow_pos_of_pos hBp _
  have hq₂ : q ^ 2 = sqrt B := quarter_sq hBp.le
  rw [zpow_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < log b) _)).2
  change 2 * K * q * log b ^ 12 ≤ sqrt b
  calc
    _ ≤ 2 * K * q * (2 ^ 12 * log B ^ 12) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = q / 2 * ((4 * K * 2 ^ 12) * log B ^ 12) := by ring
    _ ≤ q / 2 * q := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = sqrt B / 2 := by rw [← hq₂]; ring
    _ ≤ _ := hs

/-- Relative logarithmic strength error after replacing the grid strength by the desired one. -/
theorem log_error {B b c : ℝ} (hB : 0 < B) (hb : B / 2 ≤ b)
    (hgap : |b - B| ≤ c * log B) :
    |log b - log B| ≤ 2 * c * log B / B := by
  have hbp := (half_pos hB).trans_le hb
  have hmin : B / 2 ≤ min b B := le_min hb (by linarith)
  calc
    _ ≤ |b - B| / min b B := LocRegionDifference.abs_log_sub_le_ratio hbp hB
    _ ≤ |b - B| / (B / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin
    _ ≤ (c * log B) / (B / 2) := div_le_div_of_nonneg_right hgap (by positivity)
    _ = _ := by ring

/-- The inverse current side squared is controlled by the two terms of the desired error. -/
theorem inverse_side {A L i w : ℕ} {B u : ℝ}
    (hB : 1 ≤ B) (hL : 2 ≤ L) (_hw : 0 < (w : ℝ)) (hu : 0 < u)
    (hu0 : i = 0 → u = w) (hu1 : i ≠ 0 → B ^ (1 / 4 : ℝ) / L < u) :
    u⁻¹ ^ 2 ≤ (L : ℝ) ^ 2 * locPressureErr A w B := by
  have hBp := zero_lt_one.trans_le hB
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow : 1 ≤ (1 + log B) ^ A := one_le_pow₀ (by linarith [log_nonneg hB])
  have herr : B ^ (-(1 / 2 : ℝ)) ≤ locPressureErr A w B := by
    unfold locPressureErr
    have h := mul_le_mul_of_nonneg_left hpow (rpow_nonneg hBp.le (-(1 / 2 : ℝ)))
    linarith [sq_nonneg ((w : ℝ)⁻¹)]
  by_cases hi : i = 0
  · rw [hu0 hi]
    have h₁ : (w : ℝ)⁻¹ ^ 2 ≤ locPressureErr A w B := by
      unfold locPressureErr
      exact le_add_of_nonneg_right (by positivity)
    exact h₁.trans (le_mul_of_one_le_left ((sq_nonneg _).trans h₁) (by nlinarith))
  · have hq : 0 < B ^ (1 / 4 : ℝ) := rpow_pos_of_pos hBp _
    have h := inv_anti₀ (div_pos hq (by positivity : 0 < (L : ℝ))) (hu1 hi).le
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hu.le) h 2
    rw [inv_div, div_pow, quarter_sq hBp.le] at hsq
    have he : (L : ℝ) ^ 2 / sqrt B = (L : ℝ) ^ 2 * B ^ (-(1 / 2 : ℝ)) := by
      rw [sqrt_eq_rpow, rpow_neg hBp.le, div_eq_mul_inv]
    exact (hsq.trans_eq he).trans (mul_le_mul_of_nonneg_left herr (by positivity))

end SigmaModel.LocPressureNodes
