module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar estimates for the quotient expansion in the proof of Corollary 7.2. -/

public section

namespace KPZ.NormalizedTest

theorem exp_linear_error {x R : ℝ} (hx : |x| ≤ R) (hR : R ≤ 1) :
    |Real.exp x - 1 - x| ≤ R ^ 2 := by
  have he := Real.exp_bound (hx.trans hR) (n := 2) (by decide)
  norm_num [Finset.sum_range_succ] at he
  rw [show Real.exp x - 1 - x = Real.exp x - (1 + x) by ring]
  have hx₂ : x^2 ≤ R^2 := by
    rw [← sq_abs x]
    gcongr
  exact he.trans (by nlinarith only [hx₂, sq_nonneg x])

theorem exp_quadratic_error {x R : ℝ} (hx : |x| ≤ R) (hR : R ≤ 1) :
    |Real.exp x - (x + x ^ 2 / 2 + 1)| ≤ R ^ 3 := by
  have he := Real.exp_bound (hx.trans hR) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at he
  rw [show x + x ^ 2 / 2 + 1 = 1 + x + x ^ 2 / 2 by ring]
  exact he.trans (by
    calc
      _ ≤ |x| ^ 3 := by nlinarith only [pow_nonneg (abs_nonneg x) 3]
      _ ≤ _ := by gcongr)

theorem quotient_error {N D A B b R K : ℝ} (hR₀ : 0 ≤ R) (hR : R ≤ 1)
    (hD : 1 / 3 ≤ D)
    (hA : |A| ≤ K * R) (hB : |B| ≤ K * R^2) (hb : |b| ≤ R)
    (hN : |N - (A + B)| ≤ K * R^3)
    (hDb : |D - 1 - b| ≤ R^2) :
    |N / D - (A + B - A*b)| ≤ 24 * K * R^3 := by
  have hD₀ : 0 < D := by linarith
  have hR₂ : R^2 ≤ R := by nlinarith only [mul_nonneg hR₀ (sub_nonneg.mpr hR)]
  have hD₁ : |D - 1| ≤ 2*R := calc
    _ ≤ |D - 1 - b| + |b| := by
      convert abs_add_le (D-1-b) b using 2
      ring
    _ ≤ _ := by linarith only [hDb, hb, hR₂]
  rw [show N / D - (A+B-A*b) = (N-(A+B-A*b)*D)/D by
    field_simp, abs_div, abs_of_pos hD₀, div_le_iff₀ hD₀]
  have he : N - (A + B - A*b)*D =
      (N - (A+B)) - A*(D-1-b) - B*(D-1) + A*b*(D-1) := by ring
  rw [he]
  have hs₁ : |A*(D-1-b)| ≤ K*R^3 := by
    rw [abs_mul]
    calc
      _ ≤ (K*R)*R^2 := mul_le_mul hA hDb (abs_nonneg _) ((abs_nonneg _).trans hA)
      _ = _ := by ring
  have hs₂ : |B*(D-1)| ≤ 2*K*R^3 := by
    rw [abs_mul]
    calc
      _ ≤ (K*R^2)*(2*R) := mul_le_mul hB hD₁ (abs_nonneg _) ((abs_nonneg _).trans hB)
      _ = _ := by ring
  have hab : |A*b| ≤ K*R^2 := by
    rw [abs_mul]
    calc
      _ ≤ (K*R)*R := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
      _ = _ := by ring
  have hs₃ : |A*b*(D-1)| ≤ 2*K*R^3 := by
    rw [abs_mul]
    calc
      _ ≤ (K*R^2)*(2*R) := mul_le_mul hab hD₁ (abs_nonneg _) ((abs_nonneg _).trans hab)
      _ = _ := by ring
  have hnon := (abs_nonneg _).trans hN
  have sub_bound (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  calc
    _ ≤ |N-(A+B)| + |A*(D-1-b)| + |B*(D-1)| + |A*b*(D-1)| :=
      (abs_add_le ..).trans (add_le_add_left
        ((sub_bound ..).trans (add_le_add_left (sub_bound ..) _)) _)
    _ ≤ 8*K*R^3 := by linarith only [hN, hs₁, hs₂, hs₃, hnon]
    _ = (24*K*R^3)*(1/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by linarith only [hnon])

end KPZ.NormalizedTest
