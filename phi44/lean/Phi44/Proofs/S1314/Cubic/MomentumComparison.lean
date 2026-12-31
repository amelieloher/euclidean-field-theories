module

public import Phi44.Proofs.S1314.Cubic.GaussianMomentum

/-!
# Relative error of the regular momentum summand

On the annulus all three precision denominators are positive.
Relative errors of the dispersions and the source multiplier yield
a relative error of the full summand, with an absolute constant.
-/

open Matrix Real Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem abs_unit_product_step {a b e f : ℝ} (ha : |a - 1| ≤ e) (hb : |b - 1| ≤ f)
    (hB : |b| ≤ 2) :
    |a * b - 1| ≤ 2 * e + f := by
  rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]
  exact (abs_add_le ..).trans (add_le_add
    (by rw [abs_mul, mul_comm 2]; exact mul_le_mul ha hB (abs_nonneg _) ((abs_nonneg _).trans ha))
    hb)

private theorem abs_of_near_one {x e : ℝ} (hx : |x - 1| ≤ e) (he : e ≤ 1) :
    |x| ≤ 2 := by
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp hx).1, he],
    by linarith only [(abs_le.mp hx).2, he]⟩)

private theorem five_product_close {e a b c d : ℝ} (_he : 0 ≤ e) (he₁ : e ≤ 1)
    (ha : |a - 1| ≤ e) (hb : |b - 1| ≤ e) (hc : |c - 1| ≤ e) (hd : |d - 1| ≤ e) :
    |a * b * c * d ^ 2 - 1| ≤ 31 * e := by
  have h₂ := abs_unit_product_step ha hb (abs_of_near_one hb he₁)
  have h₃ := abs_unit_product_step h₂ hc (abs_of_near_one hc he₁)
  have h₄ := abs_unit_product_step h₃ hd (abs_of_near_one hd he₁)
  have h₅ := abs_unit_product_step h₄ hd (abs_of_near_one hd he₁)
  rw [pow_two, ← mul_assoc]
  linarith only [h₅]

/-- Difference of two positive three-leg resolvent summands. The
error is bounded relative to the summand with the lattice data. -/
public theorem cubic_momentum_relative_error {u e a b c x y z p : ℝ}
    (hu : 0 < u) (he : 0 ≤ e) (he₁ : e ≤ 1 / 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : |x - a| ≤ e * a) (hy : |y - b| ≤ e * b) (hz : |z - c| ≤ e * c)
    (hp : |p - 1| ≤ e) :
    |p ^ 2 / (x * y * z * (u + x + y + z) ^ 2) - 1 / (a * b * c * (u + a + b + c) ^ 2)| ≤
      (136 * e) * (p ^ 2 / (x * y * z * (u + x + y + z) ^ 2)) := by
  let d := u + a + b + c
  let w := u + x + y + z
  have hd : 0 < d := by dsimp [d]; positivity
  have hx₀ : 0 < x := by
    have hh := mul_le_mul_of_nonneg_right he₁ ha.le
    linarith only [(abs_le.mp hx).1, hh, ha]
  have hy₀ : 0 < y := by
    have hh := mul_le_mul_of_nonneg_right he₁ hb.le
    linarith only [(abs_le.mp hy).1, hh, hb]
  have hz₀ : 0 < z := by
    have hh := mul_le_mul_of_nonneg_right he₁ hc.le
    linarith only [(abs_le.mp hz).1, hh, hc]
  have hw : 0 < w := by dsimp [w]; positivity
  have h₁ : |x / a - 1| ≤ e := by
    rw [show x / a - 1 = (x - a) / a by field_simp, abs_div, abs_of_pos ha]
    exact (div_le_iff₀ ha).mpr hx
  have h₂ : |y / b - 1| ≤ e := by
    rw [show y / b - 1 = (y - b) / b by field_simp, abs_div, abs_of_pos hb]
    exact (div_le_iff₀ hb).mpr hy
  have h₃ : |z / c - 1| ≤ e := by
    rw [show z / c - 1 = (z - c) / c by field_simp, abs_div, abs_of_pos hc]
    exact (div_le_iff₀ hc).mpr hz
  have h₄ : |w / d - 1| ≤ e := by
    rw [show w / d - 1 = (w - d) / d by field_simp, abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    rw [show w - d = (x - a) + (y - b) + (z - c) by dsimp [w, d]; ring]
    have h := (abs_add_le ((x - a) + (y - b)) (z - c)).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add hx hy)) hz)
    dsimp [d]
    linarith only [h, mul_nonneg he hu.le]
  have h5 := five_product_close he (he₁.trans (by norm_num)) h₁ h₂ h₃ h₄
  have hp₀ : 1 / 2 ≤ p := by linarith only [(abs_le.mp hp).1, he₁]
  have hp₂ : |p ^ 2 - 1| ≤ 3 * e := by
    rw [show p ^ 2 - 1 = (p - 1) * (p + 1) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p + 1)]
    have hh : p + 1 ≤ 3 := by linarith only [(abs_le.mp hp).2, he₁]
    exact (mul_le_mul hp hh (by linarith) he).trans_eq (by ring)
  let A := a * b * c * d ^ 2
  let D := x * y * z * w ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hratio : D / A = (x / a) * (y / b) * (z / c) * (w / d) ^ 2 := by
    dsimp only [A, D]
    field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
  have hnum : |p ^ 2 - D / A| ≤ 34 * e := by
    rw [show p ^ 2 - D / A = (p ^ 2 - 1) - (D / A - 1) by ring, hratio]
    linarith only [(abs_sub _ _).trans (add_le_add hp₂ h5)]
  have hp₄ : (1 / 4 : ℝ) ≤ p ^ 2 := by nlinarith only [hp₀, mul_nonneg (sub_nonneg.mpr hp₀) (show 0 ≤ p + 1 / 2 by linarith)]
  change |p ^ 2 / D - 1 / A| ≤ (136 * e) * (p ^ 2 / D)
  rw [show p ^ 2 / D - 1 / A = (p ^ 2 - D / A) / D by field_simp [hD.ne', hA.ne'],
    abs_div, abs_of_pos hD, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hD.le
  nlinarith only [hnum, mul_le_mul_of_nonneg_left hp₄ (show 0 ≤ 136 * e by positivity)]

end Phi44.Proofs
