module

public import SigmaModel.Defs.Drift.Map
import Mathlib.Tactic.Ring

/-!
# The jet of the rescaled comparison path

L2424–L2433. In the quadratic entry the only rational term has a
third-order remainder. In degrees four and six the comparison is polynomial.
-/

public section

namespace SigmaModel.DriftMapFold

theorem coupled_quadratic_remainder {B α ζ t k₀ k₁ k₂ : ℝ}
    (hB : |α| + |ζ| ≤ B) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hr : 1 / 2 ≤ driftCoupling α ζ t) :
    let r := driftCoupling α ζ t
    |r * (k₀ + (t / r) * k₁ + (t / r) ^ 2 * k₂) -
      (k₀ + t * (α * k₀ + k₁) + t ^ 2 * (ζ * k₀ + k₂))| ≤
       (2 * B * |k₂|) * t ^ 3 := by
  intro r
  have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hr' : r = 1 + α * t + ζ * t ^ 2 := rfl
  have hE : r * (k₀ + (t / r) * k₁ + (t / r) ^ 2 * k₂) -
      (k₀ + t * (α * k₀ + k₁) + t ^ 2 * (ζ * k₀ + k₂)) =
      -(α + ζ * t) / r * k₂ * t ^ 3 := by
    field_simp [hr₀.ne']
    rw [hr']
    ring
  have hαζ : |α + ζ * t| ≤ B := calc
    _ ≤ |α| + |ζ * t| := abs_add_le _ _
    _ = |α| + |ζ| * t := by rw [abs_mul, abs_of_nonneg ht]
    _ ≤ |α| + |ζ| := add_le_add_right (mul_le_of_le_one_right (abs_nonneg ζ) ht₁) |α|
    _ ≤ B := hB
  have hB₀ : 0 ≤ B := (abs_nonneg α).trans ((le_add_of_nonneg_right (abs_nonneg ζ)).trans hB)
  have hdiv : |α + ζ * t| / r ≤ 2 * B := by
    apply (div_le_iff₀ hr₀).mpr
    refine hαζ.trans ?_
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * B by positivity)]
  rw [hE, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos hr₀, abs_of_nonneg (pow_nonneg ht _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (abs_nonneg _))
    (pow_nonneg ht _)

theorem coupled_quartic_remainder {α ζ t f₀ f₁ : ℝ} (hr : driftCoupling α ζ t ≠ 0) :
    let r := driftCoupling α ζ t
    r * (f₀ + t / r * f₁) - (f₀ + t * (α * f₀ + f₁)) = ζ * f₀ * t ^ 2 := by
  intro r
  have he : r = 1 + α * t + ζ * t ^ 2 := rfl
  field_simp [show r ≠ 0 from hr]
  rw [he]
  ring

theorem coupled_sextic_remainder (α ζ t g : ℝ) :
    driftCoupling α ζ t * g - g = t * ((α + ζ * t) * g) := by
  unfold driftCoupling
  ring

end SigmaModel.DriftMapFold
