module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar estimates for the coordinate recursions in paper lines 3631–3633. -/

namespace Phi44.Proofs

private theorem tori_absSquare {v w : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 2) (hw : w ∈ Set.Icc (0 : ℝ) 2) :
    |v ^ 2 - w ^ 2| ≤ 4 * |v - w| := by
  rw [show v ^ 2 - w ^ 2 = (v - w) * (v + w) by ring, abs_mul,
    abs_of_nonneg (add_nonneg hv.1 hw.1), mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by linarith only [hv.2, hw.2]) (abs_nonneg _)

/-- The change of the weighted coupling is controlled by one coupling step and one stiffness step. -/
public theorem tori_weightedStep {v w x y B β S A E e : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 2) (hw : w ∈ Set.Icc (0 : ℝ) 2)
    (hy : 0 ≤ y)
    (hvstep : |w - v| ≤ S * x ^ 2)
    (hxstep : |y - (x - β * x ^ 2)| ≤ A * x ^ 3)
    (hcoef : |β - B| ≤ E * e) :
    |w ^ 2 * y - v ^ 2 * x + B * (v ^ 2 * x ^ 2)| ≤
      4 * S * x ^ 2 * y + 4 * A * x ^ 3 + 4 * E * (e * x ^ 2) := by
  have hv₂ : v ^ 2 ≤ 4 := by nlinarith only [hv.1, hv.2, mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  have heq : w ^ 2 * y - v ^ 2 * x + B * (v ^ 2 * x ^ 2) =
      (w ^ 2 - v ^ 2) * y +
        (v ^ 2 * (y - (x - β * x ^ 2)) - v ^ 2 * ((β - B) * x ^ 2)) := by ring
  rw [heq, add_assoc]
  refine (abs_add_le ..).trans (add_le_add ?_
    ((abs_sub ..).trans (add_le_add ?_ ?_)))
  · rw [abs_mul, abs_of_nonneg hy]
    calc
      _ ≤ 4 * (S * x ^ 2) * y := mul_le_mul_of_nonneg_right ((tori_absSquare hw hv).trans
        (mul_le_mul_of_nonneg_left hvstep (by norm_num))) hy
      _ = _ := by ring
  · rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    calc
      _ ≤ 4 * (A * x ^ 3) := mul_le_mul hv₂ hxstep (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v), abs_of_nonneg (sq_nonneg x)]
    calc
      _ ≤ 4 * (E * e * x ^ 2) := mul_le_mul hv₂
        (mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)) (by positivity) (by norm_num)
      _ = _ := by ring

/-- On the stiffness window the weighted coupling is Lipschitz in the two coordinates. -/
public theorem tori_weightedDifference {v w x y : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 2) (hw : w ∈ Set.Icc (0 : ℝ) 2) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |v ^ 2 * x - w ^ 2 * y| ≤ 4 * (|v - w| + |x - y|) := by
  have hv₂ : v ^ 2 ≤ 4 := by nlinarith only [hv.1, hv.2, mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  rw [show v ^ 2 * x - w ^ 2 * y = v ^ 2 * (x - y) + (v ^ 2 - w ^ 2) * y by ring]
  have he : 4 * (|v - w| + |x - y|) = 4 * |x - y| + 4 * |v - w| := by ring
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    exact mul_le_mul_of_nonneg_right hv₂ (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy.2).trans (tori_absSquare hv hw)

/-- A bound for the difference between the two leading terms at a given level. -/
public theorem tori_weightedSquareDifference {v w x y z R H : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 2) (hw : w ∈ Set.Icc (0 : ℝ) 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (hR : 0 ≤ R) (hxb : x ≤ R * z) (hyb : y ≤ R * z)
    (hclose : |v - w| + |x - y| ≤ H * z ^ 2) :
    |v ^ 2 * x ^ 2 - w ^ 2 * y ^ 2| ≤ 8 * R * H * z ^ 3 := by
  have hx₂ : x ^ 2 ≤ R * z := by rw [pow_two]; exact (mul_le_of_le_one_right hx.1 hx.2).trans hxb
  have hxw : x + y ≤ 2 * (R * z) := by linarith only [hxb, hyb]
  have hw₂ : w ^ 2 ≤ 4 := by nlinarith only [hw.1, hw.2, mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
  have h₁ : |(v ^ 2 - w ^ 2) * x ^ 2| ≤ 8 * (R * z) * |v - w| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    calc
      _ ≤ (4 * |v - w|) * (R * z) := mul_le_mul (tori_absSquare hv hw) hx₂ (sq_nonneg x) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hR hz) (abs_nonneg (v - w))]
  have h₂ : |w ^ 2 * (x ^ 2 - y ^ 2)| ≤ 8 * (R * z) * |x - y| := by
    rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring,
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), abs_of_nonneg (add_nonneg hx.1 hy.1)]
    calc
      _ ≤ 4 * (|x - y| * (2 * (R * z))) := mul_le_mul hw₂
        (mul_le_mul_of_nonneg_left hxw (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (add_nonneg hx.1 hy.1)) (by norm_num)
      _ = _ := by ring
  rw [show v ^ 2 * x ^ 2 - w ^ 2 * y ^ 2 = (v ^ 2 - w ^ 2) * x ^ 2 + w ^ 2 * (x ^ 2 - y ^ 2) by ring]
  calc
    _ ≤ _ := (abs_add_le ..).trans (add_le_add h₁ h₂)
    _ = (8 * (R * z)) * (|v - w| + |x - y|) := by ring
    _ ≤ (8 * (R * z)) * (H * z ^ 2) := mul_le_mul_of_nonneg_left hclose (by positivity)
    _ = _ := by ring

end Phi44.Proofs
