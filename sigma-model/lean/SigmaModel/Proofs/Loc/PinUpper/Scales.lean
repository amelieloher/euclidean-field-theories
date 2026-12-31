module

public import SigmaModel.Proofs.Tools.Chain.Scales
public import SigmaModel.Statements.Loc.PinnedPressure
import all SigmaModel.Proofs.Loc.Near.CutoffScales

/-! The uniform scale choices in LocPinUpper (L3152–L3168). -/

public section

namespace SigmaModel.LocPinUpperAux

open Filter

theorem eventual_pin_scales (P D : ℝ) (hP : 1000 ≤ P) :
    ∀ᶠ b : ℝ in atTop, ∀ {n : ℕ} (s : StepScales n) (i : ℕ),
      s.P = P → s.D = D → s.InRange i b →
      2 ≤ b ∧ 2 ≤ Real.log b ∧
      (Real.sqrt b)⁻¹ * Real.log b ^ 8 ≤ s.u i ∧ s.u i ≤ 1 ∧ s.δ i ≤ b⁻¹ := by
  obtain ⟨H, hH⟩ := eventually_atTop.mp
    (Tools.eventually_log_rpow_le D (a := 1) (ε := 1) zero_lt_one zero_lt_one)
  filter_upwards [Tools.eventually_scales D (ε := 1) zero_lt_one hP,
    eventually_ge_atTop (max 4 (2 * H)), Real.tendsto_log_atTop.eventually_ge_atTop 2]
    with b hb hlarge hlog
  intro n s i hP' hD' hs
  obtain ⟨_, _, _, _, _, _, hu0, hu1, _, _, _, _, _, _, hr⟩ := hb s i hP' hD' hs
  have h1 : 4 ≤ b := (le_max_left _ _).trans hlarge
  have hh : b / 2 ≤ s.h i := by linarith [hs.2]
  have hh0 : 0 < s.h i := by linarith
  have hH' : H ≤ s.h i := by linarith [le_max_right (4 : ℝ) (2 * H)]
  have hD := hH _ hH'
  rw [one_mul, Real.rpow_one] at hD
  refine ⟨by linarith, hlog, hr.trans (by linarith), hu1, ?_⟩
  rw [StepScales.δ, stepDelta, hD']
  change Real.log (s.h i) ^ D / (s.h i) ^ 3 ≤ b⁻¹
  rw [div_le_iff₀ (by positivity)]
  have hb₀ : 0 < b := by linarith
  have h3 : b ≤ (s.h i) ^ 2 := by nlinarith [sq_nonneg (s.h i - 2)]
  calc
    _ ≤ s.h i := hD
    _ ≤ _ := by
      rw [← div_eq_inv_mul, le_div_iff₀ hb₀]
      nlinarith [mul_le_mul_of_nonneg_left h3 hh0.le]

/-- The side restriction controls the chart radius and the trace of the pinned covariance. -/
theorem pin_side_bounds {b C : ℝ} {t w n : ℕ}
    (hb : 2 ≤ b) (hl : max 2 (8 * ((n - 1 : ℕ) : ℝ) * C) ≤ Real.log b)
    (hC : 0 < C) (ht : 3 ≤ t) (hw : 3 ≤ w)
    (hside : (max t w : ℝ) ≤ Real.sqrt b * Real.log b ^ (-12 : ℤ))
    {V : ℝ} (hV : V ≤ C * t * w * Real.log (2 * w)) :
    (t : ℝ) * w ≤ b ∧
      ((t : ℝ) + w) * ((Real.sqrt b)⁻¹ * Real.log b ^ 8) ≤ 1 / 2 ∧
      4 * ((n - 1 : ℕ) : ℝ) * V ≤ b ∧
      2 * ((n - 1 : ℕ) : ℝ) * V / b ≤
        (4 * ((n - 1 : ℕ) : ℝ) * C) * t * w * b⁻¹ * Real.log b ^ 32 := by
  let s := Real.log b
  have hs : 2 ≤ s := (le_max_left _ _).trans hl
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := by linarith
  have ht' : (t : ℝ) ≤ √b * (s ^ 12)⁻¹ := by
    rw [zpow_neg] at hside
    exact (le_max_left (t : ℝ) (w : ℝ)).trans hside
  have hw' : (w : ℝ) ≤ √b * (s ^ 12)⁻¹ := by
    rw [zpow_neg] at hside
    exact (le_max_right (t : ℝ) (w : ℝ)).trans hside
  have ha : (t : ℝ) * w ≤ b * (s ^ 24)⁻¹ := by
    refine (mul_le_mul ht' hw' (by positivity) (by positivity)).trans_eq ?_
    have he : √b * (s ^ 12)⁻¹ * (√b * (s ^ 12)⁻¹) =
      (√b) ^ 2 * ((s ^ 12)⁻¹) ^ 2 := by ring
    rw [he, Real.sq_sqrt hb0.le, inv_pow, ← pow_mul]
  have hs12 : 1 ≤ s ^ 12 := one_le_pow₀ (by linarith)
  have hs24 : 1 ≤ s ^ 24 := one_le_pow₀ (by linarith)
  have ha' : (t : ℝ) * w ≤ b := ha.trans (mul_le_of_le_one_right hb0.le
    (inv_le_one_of_one_le₀ hs24))
  have hwB : (w : ℝ) ≤ b := by
    refine le_trans ?_ ha'
    have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    simpa using mul_le_mul_of_nonneg_right ht0 (show 0 ≤ (w : ℝ) by positivity)
  have hlogw : Real.log (2 * w) ≤ 2 * s := by
    have hw0 : (0 : ℝ) < w := by positivity
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hw0.ne']
    linarith [Real.log_le_log hw0 hwB, Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hh : V ≤ 2 * C * t * w * s := by
    refine hV.trans ?_
    calc
      _ ≤ C * t * w * (2 * s) := mul_le_mul_of_nonneg_left hlogw (by positivity)
      _ = _ := by ring
  refine ⟨ha', ?_, ?_, ?_⟩
  · have hsum : (t : ℝ) + w ≤ 2 * √b * (s ^ 12)⁻¹ := by linarith
    refine (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (√b)⁻¹ * s ^ 8)).trans ?_
    have hpow : 2 * √b * (s ^ 12)⁻¹ * ((√b)⁻¹ * s ^ 8) = 2 / s ^ 4 := by
      field_simp
    rw [hpow, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hs 4]
  · have hd : 8 * ((n - 1 : ℕ) : ℝ) * C ≤ s := (le_max_right _ _).trans hl
    have hx : 8 * ((n - 1 : ℕ) : ℝ) * C * s ≤ s ^ 24 := by
      refine (mul_le_mul_of_nonneg_right hd hs0.le).trans ?_
      rw [← pow_two]
      exact pow_le_pow_right₀ (by linarith : 1 ≤ s) (by norm_num)
    calc
      _ ≤ (8 * ((n - 1 : ℕ) : ℝ) * C * s) * ((t : ℝ) * w) := by
        linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * ((n - 1 : ℕ) : ℝ) by positivity)]
      _ ≤ s ^ 24 * (b * (s ^ 24)⁻¹) := by gcongr
      _ = b := by field_simp
  · have hp : s ≤ s ^ 32 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ s by linarith) (show 1 ≤ 32 by decide)
    calc
      _ ≤ 4 * ((n - 1 : ℕ) : ℝ) * C * t * w * b⁻¹ * s := by
        rw [div_eq_mul_inv]
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * ((n - 1 : ℕ) : ℝ) by positivity))
          (inv_nonneg.mpr hb0.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end SigmaModel.LocPinUpperAux
