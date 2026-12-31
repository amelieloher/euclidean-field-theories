module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixed moments in the longitudinal derivative

L3465–L3468. The pole chord and the input size have separate moment
bounds. A scaled quadratic Young inequality yields the mixed bound
with the correct power of the output size.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory

/-- A degree-p size term times a pole error of order noise is of degree p+1
in the output size after taking expectations. -/
theorem pole_size_product {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℕ) {A g B : ℝ} (hA : 0 < A) (hg : 0 < g) (hB : 0 ≤ B)
    (a c : X → ℝ) (ha : ∀ z, 0 ≤ a z) (hc : ∀ z, 0 ≤ c z)
    (ham : AEStronglyMeasurable a μ) (hcm : AEStronglyMeasurable c μ)
    (hai : Integrable (fun z => a z ^ (2 * p)) μ) (hci : Integrable (fun z => c z ^ 2) μ)
    (hAb : (∫ z, a z ^ (2 * p) ∂μ) ≤ (2 * A) ^ (2 * p))
    (hCb : (∫ z, c z ^ 2 ∂μ) ≤ B * (g * A) ^ 2) :
    Integrable (fun z => c z * a z ^ p) μ ∧
      (∫ z, c z * a z ^ p ∂μ) ≤ (B + 1) * 2 ^ p * g * A ^ (p + 1) := by
  let α := (2 * A) ^ p / (g * A)
  have hα : 0 < α := by dsimp only [α]; positivity
  let F := fun z => (α * c z ^ 2 + α⁻¹ * a z ^ (2 * p)) / 2
  have hF : Integrable F μ :=
    ((hci.const_mul α).add (hai.const_mul α⁻¹)).div_const 2
  have hle (z : X) : c z * a z ^ p ≤ F z := by
    have H := sq_nonneg (α * c z - a z ^ p)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    change c z * a z ^ p * 2 ≤ α * c z ^ 2 + α⁻¹ * a z ^ (2 * p)
    apply le_of_mul_le_mul_right _ hα
    rw [add_mul, mul_right_comm α⁻¹, inv_mul_cancel₀ hα.ne', one_mul,
      mul_comm 2 p, pow_mul, pow_two]
    nlinarith only [H]
  have hi := hF.mono' (hcm.mul (ham.pow p)) (ae_of_all μ fun z => by
    change ‖c z * a z ^ p‖ ≤ F z
    rw [Real.norm_of_nonneg (mul_nonneg (hc z) (pow_nonneg (ha z) _))]
    exact hle z)
  refine ⟨hi, (integral_mono hi hF hle).trans ?_⟩
  unfold F
  rw [integral_div, integral_add (hci.const_mul α) (hai.const_mul α⁻¹),
    integral_const_mul, integral_const_mul]
  refine (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hCb hα.le)
    (mul_le_mul_of_nonneg_left hAb (inv_nonneg.mpr hα.le))) (by norm_num)).trans ?_
  have he : (α * (B * (g * A) ^ 2) + α⁻¹ * (2 * A) ^ (2 * p)) / 2 =
      ((B + 1) * (2 * A) ^ p * (g * A)) / 2 := by
    dsimp only [α]
    rw [mul_comm 2 p, pow_mul]
    field_simp
  rw [he, mul_pow, pow_succ A p]
  have hh : 0 ≤ (B + 1) * (2 : ℝ) ^ p * g * (A ^ p * A) := by positivity
  nlinarith only [hh]

end SigmaModel.SpinContraction
