module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The sharper normalization estimate on the retained entry interval
in paper line 2297. -/

namespace Phi44.Proofs

/-- Inside the entry walls the Gaussian approximation controls the
absolute bare mass and therefore the two initial coordinate errors. -/
public theorem shooting_entry_normalization {mass t g D a r G z : ℝ}
    (hm : mass ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) (hg : 0 < g) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hr : |r| ≤ a + g)
    (hr₁ : |r - ((1 + mass / 64)⁻¹ * mass - t)| ≤ D * g)
    (hG : |6 * G - 6 * g * ((1 + mass / 64)⁻¹) ^ 4| ≤ D * g ^ 2)
    (hz : |z - ((1 + mass / 64)⁻¹) ^ 2| ≤ D * g) :
    |z - 1| + |G / g - 1| ≤ (4 * D + 4) * (g + t + a) := by
  let θ := (1 + mass / 64)⁻¹
  have hd : 0 < 1 + mass / 64 := by linarith only [hm.1]
  have hθ : 0 < θ := inv_pos.mpr hd
  have hθlo : 1 / 2 ≤ θ := by
    have hh := inv_anti₀ hd (show 1 + mass / 64 ≤ 2 by linarith only [hm.2])
    norm_num at hh
    exact hh
  have hθhi : θ ≤ 2 := (inv_le_iff_one_le_mul₀ hd).mpr (by linarith only [hm.1])
  have he : θ - 1 = -θ * mass / 64 := by
    unfold θ
    field_simp [hd.ne', (show 64 + mass ≠ 0 by linarith only [hm.1])]
    ring
  have hθdiff : |θ - 1| ≤ |mass| / 32 := by
    rw [he, abs_div, abs_mul, abs_neg, abs_of_pos hθ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
    have hh := mul_le_mul_of_nonneg_right hθhi (abs_nonneg mass)
    linarith only [hh]
  have hθsq : |θ ^ 2 - 1| ≤ 3 * (|mass| / 32) := by
    rw [show θ ^ 2 - 1 = (θ - 1) * (θ + 1) by ring, abs_mul, abs_of_nonneg (by linarith only [hθ] : 0 ≤ θ + 1)]
    rw [mul_comm 3]
    exact mul_le_mul hθdiff (by linarith only [hθhi]) (by positivity) (by positivity)
  have hθpow : |θ ^ 4 - 1| ≤ 5 * (3 * (|mass| / 32)) := by
    rw [show θ ^ 4 - 1 = (θ ^ 2 - 1) * (θ ^ 2 + 1) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 + 1)]
    have hh := pow_le_pow_left₀ hθ.le hθhi 2
    rw [mul_comm 5]
    exact mul_le_mul hθsq (by nlinarith only [hh]) (by positivity) (by positivity)
  have hm' : |mass| ≤ 2 * (t + (D + 1) * g + a) := by
    change |r - (θ * mass - t)| ≤ D * g at hr₁
    have hh := abs_add_le (θ * mass - t) t
    rw [sub_add_cancel, abs_mul, abs_of_pos hθ, abs_of_nonneg ht] at hh
    have hh' := abs_add_le (θ * mass - t - r) r
    rw [sub_add_cancel, abs_sub_comm _ r] at hh'
    have h := mul_le_mul_of_nonneg_right hθlo (abs_nonneg mass)
    nlinarith only [hh, hh', hr₁, hr, h]
  have hGr : |G / g - θ ^ 4| ≤ D * g / 6 := by
    change |6 * G - 6 * g * θ ^ 4| ≤ D * g ^ 2 at hG
    rw [show G / g - θ ^ 4 = (6 * G - 6 * g * θ ^ 4) / (6 * g) by field_simp [hg.ne'],
      abs_div, abs_of_pos (by positivity : 0 < 6 * g), div_le_iff₀ (by positivity : 0 < 6 * g)]
    nlinarith only [hG]
  change |z - θ ^ 2| ≤ D * g at hz
  have zz : |z - 1| ≤ D * g + 3 * (|mass| / 32) := by
    rw [show z - 1 = (z - θ ^ 2) + (θ ^ 2 - 1) by ring]
    exact (abs_add_le ..).trans (add_le_add hz hθsq)
  have GG : |G / g - 1| ≤ D * g / 6 + 5 * (3 * (|mass| / 32)) := by
    rw [show G / g - 1 = (G / g - θ ^ 4) + (θ ^ 4 - 1) by ring]
    exact (abs_add_le ..).trans (add_le_add hGr hθpow)
  nlinarith only [zz, GG, hm', mul_nonneg hD ht, mul_nonneg hD hg.le, mul_nonneg hD ha, ht, hg, ha]

end Phi44.Proofs
