module

public import Phi44.Defs.S8b.Flow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Conversion of the accumulated error bounds to the positive comparison
estimates in paper lines 2317–2322. -/

namespace Phi44.Proofs

/-- The inverse-coupling bound from the accumulated error. The smallness
assumptions absorb the constant and linear-in-level errors separately. -/
public theorem shooting_inverse_comparison {g G₀ G β D : ℝ} {j : ℕ}
    (hg : 0 < g) (hG₀ : 0 < G₀) (_hG : 0 < G) (hβ : 0 < β) (_hD : 0 ≤ D)
    (h₀ : |G₀ / g - 1| ≤ 1 / 10) (hDg : D * g ≤ 1 / 8) (hDβ : D * g ≤ β / 4)
    (h : |G⁻¹ - G₀⁻¹ - β * j| ≤ D * (1 + g * j)) :
    1 / 2 * (g⁻¹ + β * j) < G⁻¹ ∧ G⁻¹ < 2 * (g⁻¹ + β * j) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have h₁ : 9 / 10 * g ≤ G₀ := by
    have hh := (le_div_iff₀ hg).mp (show (9 / 10 : ℝ) ≤ G₀ / g by linarith only [(abs_le.mp h₀).1])
    exact hh
  have h₂ : G₀ ≤ 11 / 10 * g := by
    exact (div_le_iff₀ hg).mp (by linarith only [(abs_le.mp h₀).2])
  have hs₁ : (10 / 11 : ℝ) * g⁻¹ ≤ G₀⁻¹ := by
    have hh := inv_anti₀ hG₀ h₂
    simpa only [mul_inv_rev, inv_div, mul_comm g⁻¹] using hh
  have hs₂ : G₀⁻¹ ≤ (10 / 9 : ℝ) * g⁻¹ := by
    have hh := inv_anti₀ (show 0 < (9 / 10 : ℝ) * g by positivity) h₁
    simpa only [mul_inv_rev, inv_div, mul_comm g⁻¹] using hh
  have hd : D ≤ 1 / 8 * g⁻¹ := by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hg).mpr hDg
  have hl := mul_le_mul_of_nonneg_right hDβ hj
  have hβj := mul_nonneg hβ.le hj
  obtain ⟨hlow, hhigh⟩ := abs_le.mp h
  exact ⟨by nlinarith only [hs₁, hd, hl, hlow, inv_pos.mpr hg, hβj],
    by nlinarith only [hs₂, hd, hl, hhigh, inv_pos.mpr hg, hβj]⟩

/-- The inverse comparison implies the coupling comparison and the
strict upper bound needed for the open window. -/
public theorem shooting_coupling_comparison {g G β : ℝ} {j : ℕ}
    (hg : 0 < g) (hG : 0 < G) (hβ : 0 < β)
    (hlo : 1 / 2 * (g⁻¹ + β * j) < G⁻¹) (hhi : G⁻¹ < 2 * (g⁻¹ + β * j)) :
    (1 / (2 * max 1 β)) * couplingScale g j ≤ G ∧
      G ≤ (2 / min 1 β) * couplingScale g j ∧ G < 2 * g := by
  let a := g⁻¹ + (j : ℝ)
  let d := g⁻¹ + β * j
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hg' := inv_pos.mpr hg
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hmin : 0 < min 1 β := lt_min one_pos hβ
  have hmax : 0 < max 1 β := zero_lt_one.trans_le (le_max_left _ _)
  have hbound₁ : min 1 β * a ≤ d := by
    dsimp [a, d]
    rw [mul_add]
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 β) hg'.le)
      (mul_le_mul_of_nonneg_right (min_le_right 1 β) hj)
  have hbound₂ : d ≤ max 1 β * a := by
    dsimp [a, d]
    rw [mul_add]
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 β) hg'.le)
      (mul_le_mul_of_nonneg_right (le_max_right 1 β) hj)
  have h₁ : ((2 * max 1 β) * a)⁻¹ ≤ G := by
    rw [← inv_inv G]
    exact inv_anti₀ (inv_pos.mpr hG) (hhi.le.trans (by linarith only [hbound₂]))
  have h₂ : G ≤ (1 / 2 * (min 1 β * a))⁻¹ := by
    rw [← inv_inv G]
    exact inv_anti₀ (by positivity) ((mul_le_mul_of_nonneg_left hbound₁ (by norm_num)).trans hlo.le)
  refine ⟨?_, ?_, ?_⟩
  · change (1 / (2 * max 1 β)) * a⁻¹ ≤ G
    simpa only [mul_inv_rev, one_div, mul_comm a⁻¹] using h₁
  · change G ≤ (2 / min 1 β) * a⁻¹
    rw [mul_inv_rev, mul_inv_rev] at h₂
    rw [div_eq_mul_inv]
    convert h₂ using 1
    norm_num
    ring
  · rw [← inv_inv G, show 2 * g = (1 / 2 * g⁻¹)⁻¹ by rw [mul_inv_rev, inv_inv]; norm_num; ring]
    exact inv_strictAnti₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hβ.le hj)) (by norm_num)).trans_lt hlo)

/-- The normalized error in the logarithmic recurrence controls the
ratio of the derivative and the cube root of the coupling ratio. -/
public theorem shooting_log_comparison {G G₀ z z₀ : ℝ} (hG : 0 < G) (hG₀ : 0 < G₀)
    (hz : 0 < z) (hz₀ : 0 < z₀)
    (h : |Real.log (z / z₀) - Real.log (G / G₀) / 3| ≤ 1) :
    z₀ * (G / G₀) ^ (1 / 3 : ℝ) * Real.exp (-1) ≤ z ∧
      z ≤ z₀ * (G / G₀) ^ (1 / 3 : ℝ) * Real.exp 1 := by
  have hp : 0 < G / G₀ := div_pos hG hG₀
  have hq : 0 < z / z₀ := div_pos hz hz₀
  have he : Real.log ((G / G₀) ^ (1 / 3 : ℝ)) = Real.log (G / G₀) / 3 := by
    rw [Real.log_rpow hp]
    ring
  rw [← he] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have h₁ : Real.log ((G / G₀) ^ (1 / 3 : ℝ)) + (-1) ≤ Real.log (z / z₀) := by
    linarith only [hlo]
  have h₂ : Real.log (z / z₀) ≤ Real.log ((G / G₀) ^ (1 / 3 : ℝ)) + 1 := by
    linarith only [hhi]
  have hx : 0 < (G / G₀) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hp _
  apply_fun Real.exp at h₁ h₂
  · rw [Real.exp_add, Real.exp_log hx, Real.exp_log hq] at h₁
    rw [Real.exp_add, Real.exp_log hx, Real.exp_log hq] at h₂
    exact ⟨by linarith only [(le_div_iff₀ hz₀).mp h₁], by linarith only [(div_le_iff₀ hz₀).mp h₂]⟩
  · exact Real.exp_monotone
  · exact Real.exp_monotone

end Phi44.Proofs
