module

public import SigmaModel.Defs.Density

/-! Uniform continuity of the five integer strength prefactors
(L7017–L7019). -/

public section

namespace SigmaModel

/-- The exponents of the five polynomial orders are minus one, zero and one. -/
theorem polyOrders_exponent (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    (p.2 : ℤ) - p.1 = -1 ∨ (p.2 : ℤ) - p.1 = 0 ∨ (p.2 : ℤ) - p.1 = 1 := by
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h | h | h | h | h <;> subst p <;> norm_num

/-- On a bounded set separated from zero, all five strength prefactors
have a common bound and a common Lipschitz constant. -/
theorem polyOrders_strength_bound (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (z w : ℂ) (r B : ℝ) (hr : 0 < r) (hzr : r ≤ ‖z‖) (hwr : r ≤ ‖w‖)
    (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖z ^ ((p.2 : ℤ) - p.1)‖ ≤ max B (max 1 r⁻¹) ∧
      ‖w ^ ((p.2 : ℤ) - p.1)‖ ≤ max B (max 1 r⁻¹) ∧
      ‖z ^ ((p.2 : ℤ) - p.1) - w ^ ((p.2 : ℤ) - p.1)‖ ≤
        max 1 (r ^ 2)⁻¹ * ‖z - w‖ := by
  rcases polyOrders_exponent p hp with h | h | h
  · rw [h]
    simp only [zpow_neg_one, norm_inv]
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      simp at hzr
      linarith
    have hw0 : w ≠ 0 := by
      intro h
      subst w
      simp at hwr
      linarith
    refine ⟨inv_anti₀ hr hzr |>.trans
      ((le_max_right _ _).trans (le_max_right _ _)),
      inv_anti₀ hr hwr |>.trans
        ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
    have he : z⁻¹ - w⁻¹ = (w - z) / (z * w) := by field_simp [hz0, hw0]
    rw [he, norm_div, norm_mul, norm_sub_rev]
    have hm : r ^ 2 ≤ ‖z‖ * ‖w‖ := by
      rw [pow_two]
      exact mul_le_mul hzr hwr hr.le (norm_nonneg _)
    calc
      _ ≤ ‖z - w‖ / r ^ 2 := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hm
      _ = (r ^ 2)⁻¹ * ‖z - w‖ := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · rw [h]
    simp only [zpow_zero, norm_one, sub_self, norm_zero]
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans (le_max_right _ _), by positivity⟩
  · rw [h]
    simp only [zpow_one]
    exact ⟨hz.trans (le_max_left _ _), hw.trans (le_max_left _ _),
      by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 (r ^ 2)⁻¹) (norm_nonneg (z - w))⟩

end SigmaModel
