module

public import SigmaModel.Proofs.Cost.AngleChord.Scales

/-! The elementary short-depth scalar estimate of L5016–L5018. -/

public section

namespace SigmaModel.CostAngleChord

open Real

/-- The martingale, bias and endpoint bounds in the short-depth regime. -/
theorem final_scale {B : ℝ} {h : ℕ} (hB : 1 ≤ B) (hh : 1 ≤ h)
    (hshort : (h : ℝ) ≤ 2 * B ^ (2 / 3 : ℝ))
    {q a c A γ : ℝ} (hq : 2 ≤ q) (_ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) :
    let r := (sqrt B)⁻¹
    sqrt ((q - 1) * h) * (a * r + c * r ^ 2) + h * (c * r ^ 2) + c * r +
      (A + 2 * γ * h) / B ≤
    (sqrt (q - 1) * (a + c) + 3 * c + A + 4 * γ) * sqrt (h / B) := by
  intro r
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hroot : 1 ≤ sqrt B := one_le_sqrt.mpr hB
  have hr : 0 < r := inv_pos.mpr (sqrt_pos.mpr hBp)
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ hroot
  have hr₂ : r ^ 2 = B⁻¹ := by dsimp [r]; rw [inv_pow, sq_sqrt hBp.le]
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhB : (h : ℝ) ≤ 2 * B := by
    refine hshort.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    calc
      B ^ (2 / 3 : ℝ) ≤ B ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = _ := rpow_one _
  let s := sqrt ((h : ℝ) / B)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs₂ : s ^ 2 = h / B := sq_sqrt (by positivity)
  have hs₁ : s ≤ 2 := by
    apply (sq_le_sq₀ hs (by norm_num)).mp
    rw [hs₂, show (2 : ℝ) ^ 2 = 4 by norm_num, div_le_iff₀ hBp]
    linarith
  have hsR : r ≤ s := by
    apply (sq_le_sq₀ hr.le hs).mp
    rw [hr₂, hs₂, ← one_div]
    exact div_le_div_of_nonneg_right hh₁ hBp.le
  have hBias : h * r ^ 2 ≤ 2 * s := by
    rw [hr₂, ← div_eq_mul_inv, ← hs₂]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  have hrsq : r ^ 2 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  have hA₀ : r ^ 2 ≤ s := hrsq.trans hsR
  have hmul : sqrt ((q - 1) * h) * r = sqrt (q - 1) * s := by
    rw [sqrt_mul (by linarith : 0 ≤ q - 1)]
    dsimp [r, s]
    rw [sqrt_div (Nat.cast_nonneg h), div_eq_mul_inv]
    ring
  have hmart : sqrt ((q - 1) * h) * (a * r + c * r ^ 2) ≤
      sqrt (q - 1) * (a + c) * s := by
    have hsmall : a * r + c * r ^ 2 ≤ (a + c) * r := by
      have hh := mul_le_mul_of_nonneg_left
        hrsq hc
      linarith only [hh]
    refine (mul_le_mul_of_nonneg_left hsmall (sqrt_nonneg _)).trans_eq ?_
    calc
      _ = (a + c) * (sqrt ((q - 1) * h) * r) := by ring
      _ = _ := by rw [hmul]; ring
  have hb := mul_le_mul_of_nonneg_left hBias hc
  have he := mul_le_mul_of_nonneg_left hsR hc
  have hEnd : (A + 2 * γ * h) / B ≤ (A + 4 * γ) * s := by
    calc
      _ = A * r ^ 2 + (2 * γ) * s ^ 2 := by rw [hr₂, hs₂]; ring
      _ ≤ A * s + (2 * γ) * (2 * s) := add_le_add
        (mul_le_mul_of_nonneg_left hA₀ hA)
        (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)])
          (by positivity))
      _ = _ := by ring
  have hb' : h * (c * r ^ 2) ≤ c * (2 * s) := by
    calc
      _ = c * (h * r ^ 2) := by ring
      _ ≤ _ := hb
  change sqrt ((q - 1) * h) * (a * r + c * r ^ 2) + h * (c * r ^ 2) +
      c * r + (A + 2 * γ * h) / B ≤
    (sqrt (q - 1) * (a + c) + 3 * c + A + 4 * γ) * s
  calc
    _ ≤ _ := add_le_add (add_le_add (add_le_add hmart hb') he) hEnd
    _ = _ := by ring

end SigmaModel.CostAngleChord
