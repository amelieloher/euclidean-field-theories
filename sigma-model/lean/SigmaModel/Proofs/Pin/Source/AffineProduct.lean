module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! First-order product estimate for PinSourceAffine, L4430–L4434. -/

public section

namespace SigmaModel.PinSourceChart

/-- Product of a first-order scalar multiplier and a first-order rotation source.
The first-order size of the source enters the quadratic error. -/
theorem affine_product_error {g R B K H : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hH : 0 ≤ H)
    {t t₀ t₁ F U A : ℝ}
    (ht : |t| ≤ B) (ht₁ : |t₁| ≤ B * R)
    (htErr : |t - t₀ - g * t₁| ≤ B * g ^ 2 * R ^ 2)
    (hU : |U| ≤ K) (hA : |A| ≤ H)
    (hF : |F - (U + g * A)| ≤ K * g ^ 2)
    (hgR : g * R ≤ 1) :
    |t * F - (t₀ * U + g * (t₀ * A + t₁ * U))| ≤
      B * g ^ 2 * (K + K * R ^ 2 + 2 * H * R) := by
  have he : t * F - (t₀ * U + g * (t₀ * A + t₁ * U)) =
      t * (F - (U + g * A)) + (t - t₀ - g * t₁) * U +
        (t - t₀ - g * t₁) * (g * A) + g ^ 2 * t₁ * A := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h1 := (abs_add_le (t * (F - (U + g * A)) + (t - t₀ - g * t₁) * U)
    ((t - t₀ - g * t₁) * (g * A))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have h2 : |t * (F - (U + g * A))| ≤ B * (K * g ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul ht hF (abs_nonneg _) hB
  have h3 : |(t - t₀ - g * t₁) * U| ≤ (B * g ^ 2 * R ^ 2) * K := by
    rw [abs_mul]
    exact mul_le_mul htErr hU (abs_nonneg _) (by positivity)
  have h4 : |(t - t₀ - g * t₁) * (g * A)| ≤ B * g ^ 2 * R * H := by
    rw [abs_mul, abs_mul, abs_of_nonneg hg]
    calc
      _ ≤ (B * g ^ 2 * R ^ 2) * (g * H) :=
        mul_le_mul htErr (mul_le_mul_of_nonneg_left hA hg) (by positivity) (by positivity)
      _ = (B * g ^ 2 * R * H) * (g * R) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hgR
  have h5 : |g ^ 2 * t₁ * A| ≤ B * g ^ 2 * R * H := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hg]
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left ht₁ (sq_nonneg g))
      hA (abs_nonneg A) (by positivity : 0 ≤ g ^ 2 * (B * R))]
  linarith only [h1, h2, h3, h4, h5]


end SigmaModel.PinSourceChart
