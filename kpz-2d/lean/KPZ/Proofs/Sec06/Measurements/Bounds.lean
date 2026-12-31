module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Real.Pi.Bounds

/-! Interpolation of the two covariance bounds in Steps 1 and 2 of the proof of Proposition 6.11. -/

noncomputable section

open Real

namespace KPZ.MeasurementExpansion

private theorem interpolate {x a b s : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (hxb : x ≤ b)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    x ≤ a ^ s * b ^ (1 - s) := by
  calc
    x = x ^ s * x ^ (1 - s) := by rw [← Real.rpow_add' hx (by linarith), add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow hx hxa hs)
      (Real.rpow_le_rpow hx hxb (sub_nonneg.mpr hs'))
      (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans hxa) _)

public theorem covariance_remainder_bound {n : ℕ} (hn : 1 ≤ n) {C r α u x : ℝ}
    (hC : 0 ≤ C) (hr : 1 ≤ r) (hu : 0 < u) (hα : (n : ℝ) ≤ α) (hx : 0 ≤ x)
    (hsmall : u * Real.log r ≤ 1 → x ≤ C * r ^ α * u ^ n)
    (hdecay : x ≤ C * r ^ (-((n - 1 : ℝ) * α + 3 * n))) :
    x ≤ C * r ^ (-3 : ℝ) * u ^ (n - 1) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  let s : ℝ := ((n : ℝ) - 1) / n
  have hns : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hns) hn'.le
  have hs' : s ≤ 1 := (div_le_iff₀ hn').mpr (by linarith)
  have hlocal : x ≤ C * r ^ α * u ^ n := by
    by_cases h : u * Real.log r ≤ 1
    · exact hsmall h
    · have hlog : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr').trans (by linarith)
      have hur : 1 ≤ r * u := by
        have := mul_le_mul_of_nonneg_right hlog hu.le
        linarith only [this, mul_comm (Real.log r) u, not_le.mp h]
      have hpol : 1 ≤ r ^ α * u ^ n := calc
        1 ≤ (r * u) ^ n := one_le_pow₀ hur
        _ = r ^ n * u ^ n := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hr hα) (by positivity)
      calc
        x ≤ C * r ^ (-((n - 1 : ℝ) * α + 3 * n)) := hdecay
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hr
          (neg_nonpos.mpr (add_nonneg (mul_nonneg (sub_nonneg.mpr hns) (zero_le_one.trans (hns.trans hα))) (by positivity)))) hC
        _ ≤ C * (r ^ α * u ^ n) := mul_le_mul_of_nonneg_left hpol hC
        _ = _ := by ring
  have h := interpolate hx hlocal hdecay hs hs'
  have hexp : α * s + -((n - 1 : ℝ) * α + 3 * n) * (1 - s) = -3 := by
    dsimp [s]
    field_simp
    ring
  have hexp' : (n : ℝ) * s = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    dsimp [s]
    field_simp
  calc
    x ≤ (C * r ^ α * u ^ n) ^ s *
        (C * r ^ (-((n - 1 : ℝ) * α + 3 * n))) ^ (1 - s) := h
    _ = (C ^ s * C ^ (1 - s)) *
        (r ^ (α * s) * r ^ (-((n - 1 : ℝ) * α + 3 * n) * (1 - s))) *
        u ^ ((n : ℝ) * s) := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hu.le _),
        Real.mul_rpow hC (Real.rpow_nonneg hr'.le _),
        Real.mul_rpow hC (Real.rpow_nonneg hr'.le _),
        ← Real.rpow_mul hr'.le, ← Real.rpow_mul hr'.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
      ring
    _ = _ := by
      rw [← Real.rpow_add' hC (by linarith), add_sub_cancel, Real.rpow_one,
        ← Real.rpow_add hr', hexp, hexp', Real.rpow_natCast]

public theorem covariance_comparison_bound {C r α e x : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (he : 0 ≤ e) (hx : 0 ≤ x)
    (hg : x ≤ C * r ^ α * e) (hd : x ≤ C * r ^ (-α - 6)) :
    x ≤ C * r ^ (-3 : ℝ) * e ^ (1 / 2 : ℝ) := by
  calc
    x ≤ (C * r ^ α * e) ^ (1 / 2 : ℝ) * (C * r ^ (-α - 6)) ^ (1 - 1 / 2 : ℝ) :=
      interpolate hx hg hd (by norm_num) (by norm_num)
    _ = _ := by
      norm_num only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      rw [Real.mul_rpow (by positivity) he, Real.mul_rpow hC (Real.rpow_nonneg hr.le _),
        Real.mul_rpow hC (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
        ← Real.rpow_mul hr.le]
      calc
        _ = (C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) *
            (r ^ (α * (1 / 2 : ℝ)) * r ^ ((-α - 6) * (1 / 2 : ℝ))) *
            e ^ (1 / 2 : ℝ) := by ring
        _ = _ := by
          rw [← Real.rpow_add' hC (by norm_num), ← Real.rpow_add hr]
          rw [show α * (1 / 2 : ℝ) + (-α - 6) * (1 / 2) = -3 by ring]
          norm_num

end KPZ.MeasurementExpansion
