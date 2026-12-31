module

public import SigmaModel.Statements.Mob.Response
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Scale preparation for the use of MobWaveScales at L5658–L5664. -/

public section

namespace SigmaModel.MobUpperProfile

open Real

theorem box_side_ge {L : ℕ} (hL : 2 ≤ L) {r B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    r * B ^ (1 / 3 : ℝ) ≤ (L : ℝ) ^ mobWaveBoxLevel L r B := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  rw [mobWaveBoxLevel, ← Real.rpow_natCast]
  exact (logb_le_iff_le_rpow hL' (mul_pos hr (rpow_pos_of_pos hB _))).mp (Nat.le_ceil _)

/-- A large remaining strength at the box level forces the physical strength above one.
This deals with the increasing-branch endpoint before applying the wave scale statement. -/
theorem physical_strength_ge_one {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β r B Bᵣ : ℝ} (hBᵣ : IsRemaining n β r Bᵣ)
    (hB : IsRemaining n β ((L : ℝ) ^ mobWaveBoxLevel L r Bᵣ) B)
    (hbig : 100 * (n : ℝ) ≤ B) :
    1 ≤ Bᵣ := by
  by_contra hn1
  have hbr : Bᵣ < 1 := lt_of_not_ge hn1
  have hπ : 0 < 2 * π := by positivity
  have hbrp : 0 < Bᵣ := (inv_pos.mpr hπ).trans_le hBᵣ.2.2.1
  have hr := zero_lt_one.trans_le hBᵣ.1
  have hs := box_side_ge hL hr hbrp
  have hlog := log_le_log (mul_pos hr (rpow_pos_of_pos hbrp _)) hs
  rw [log_mul hr.ne' (rpow_pos_of_pos hbrp _).ne', log_rpow hbrp] at hlog
  have hcmp : logLength n B ≤ logLength n Bᵣ - (1 / 3 : ℝ) * log Bᵣ := by
    linarith only [hlog, hB.2.2.2, hBᵣ.2.2.2]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) - 2 := by linarith
  have hlo : -8 ≤ log Bᵣ := by
    have h := log_le_log (inv_pos.mpr hπ) hBᵣ.2.2.1
    rw [log_inv] at h
    linarith [log_le_sub_one_of_pos hπ, pi_lt_four]
  have hbpos : 0 < B := by linarith
  have hup : logLength n Bᵣ ≤ logLength n 1 :=
    (logLength_strictMonoOn hn).monotoneOn hBᵣ.2.2.1
      (by
        change (2 * π)⁻¹ ≤ (1 : ℝ)
        apply inv_le_one_of_one_le₀
        linarith [pi_gt_three]) hbr.le
  have hcmp' : logLength n B ≤ logLength n 1 + 8 / 3 := by linarith
  unfold logLength at hcmp'
  rw [log_one, sub_zero, mul_one, div_add' _ _ _ hnpos.ne'] at hcmp'
  have hineq := (div_le_div_iff_of_pos_right hnpos).mp hcmp'
  have hbb : 2 * π * B - log B ≥ B := by
    nlinarith [log_le_sub_one_of_pos hbpos, pi_gt_three,
      mul_nonneg (show 0 ≤ 2 * π - 6 by linarith [pi_gt_three]) hbpos.le]
  nlinarith [pi_lt_four]

theorem box_scale_access {n L N : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β r Bᵣ : ℝ} {B : ℕ → ℝ}
    (hBᵣ : IsRemaining n β r Bᵣ) (hB : ∀ i ≤ N, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hJ : mobWaveBoxLevel L r Bᵣ ≤ N) (hbig : 100 * (n : ℝ) ≤ B (mobWaveBoxLevel L r Bᵣ)) :
    r ≤ (L : ℝ) ^ N ∧
      B (mobWaveBoxLevel L r Bᵣ) ≤ B ⌊Real.logb L r⌋₊ := by
  let J := mobWaveBoxLevel L r Bᵣ
  let j := ⌊Real.logb L r⌋₊
  have hBr := physical_strength_ge_one hn hL hBᵣ (hB J hJ) hbig
  have hr := zero_lt_one.trans_le hBᵣ.1
  have hs := box_side_ge hL hr (zero_lt_one.trans_le hBr)
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hLpos : 0 < (L : ℝ) := by linarith
  have hrs : r ≤ (L : ℝ) ^ J := by
    exact (le_mul_of_one_le_right hr.le (one_le_rpow hBr (by norm_num))).trans hs
  have hj : j ≤ J := by
    have hlog := (logb_le_iff_le_rpow hL' hr).mpr
      (show r ≤ (L : ℝ) ^ (J : ℝ) by rwa [Real.rpow_natCast])
    exact Nat.floor_le_of_le hlog
  refine ⟨hrs.trans (pow_le_pow_right₀ hL'.le hJ), ?_⟩
  have h0 := hB j (hj.trans hJ)
  have h1 := hB J hJ
  apply (logLength_strictMonoOn hn).le_iff_le h1.2.2.1 h0.2.2.1 |>.1
  rw [h0.2.2.2, h1.2.2.2]
  exact sub_le_sub_left (log_le_log (pow_pos hLpos _) (pow_le_pow_right₀ hL'.le hj)) _

theorem epsilon_cube {B : ℝ} (hB : 0 < B) : mobEpsilon B ^ 3 * B = 1 := by
  rw [mobEpsilon, ← Real.rpow_natCast, ← Real.rpow_mul hB.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ hB.ne']

theorem box_ratio_error {B r s C : ℝ} (hB : 0 < B) (hr : 0 < r) (hs : 0 < s)
    (h : s / r ≤ C / mobEpsilon B) :
    s ^ 2 / (B * r ^ 2) ≤ C ^ 2 * mobEpsilon B := by
  have he : 0 < mobEpsilon B := Real.rpow_pos_of_pos hB _
  have hsq := pow_le_pow_left₀ (div_nonneg hs.le hr.le) h 2
  have hh := div_le_div_of_nonneg_right hsq hB.le
  rw [div_pow, div_pow] at hh
  convert hh using 1
  · ring
  · have hBε := epsilon_cube hB
    field_simp [he.ne', hB.ne']
    linear_combination C ^ 2 * hBε

end SigmaModel.MobUpperProfile
