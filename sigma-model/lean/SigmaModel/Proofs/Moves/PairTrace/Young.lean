module

public import Mathlib.Analysis.MeanInequalities

/-!
# Scaled Young inequality for the five-halves chord power (P2:L1618–1621)
-/

public section

namespace SigmaModel.PairTrace

/-- Young's inequality with a loss on the deficit mass and the slope scale. -/
theorem young_slope (C κ L s g : ℝ) (hC : 0 ≤ C) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hL : 0 < L) (hs : 0 ≤ s) (hg : |g| ≤ 2/L) :
    C*g^2*s^(1/4 : ℝ) ≤ κ*s^(5/4 : ℝ) +
      (4*C/κ)^(5/4 : ℝ) * L^(-5/2 : ℝ) := by
  let B := 4*C/κ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsq : g^2 ≤ (2/L)^2 := by
    nlinarith [abs_nonneg g, sq_abs g, sq_nonneg (|g| - 2/L),
      mul_nonneg (sub_nonneg.mpr hg) (add_nonneg (abs_nonneg g) (by positivity : 0 ≤ 2/L))]
  have h₁ : C*g^2*s^(1/4 : ℝ) ≤ (κ*s^(1/4 : ℝ))*(B*L^(-2 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC)
      (Real.rpow_nonneg hs (1/4 : ℝ))
    rw [Real.rpow_neg hL.le, Real.rpow_two]
    dsimp [B]
    convert h using 1
    field_simp
    ring
  have hy := Real.young_inequality_of_nonneg
    (mul_nonneg hκ.le (Real.rpow_nonneg hs (1/4 : ℝ)))
    (mul_nonneg hB (Real.rpow_nonneg hL.le (-2 : ℝ)))
    (show Real.HolderConjugate 5 (5/4) by rw [Real.holderConjugate_iff]; norm_num)
  have hκp : κ ^ (5 : ℝ) ≤ κ := by
    calc
      κ ^ (5 : ℝ) ≤ κ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hκ hκ1 (by norm_num)
      _ = κ := Real.rpow_one κ
  have he : (κ*s^(1/4 : ℝ))^(5 : ℝ) = κ^(5 : ℝ)*s^(5/4 : ℝ) := by
    rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hs _), ← Real.rpow_mul hs]
    congr 1
    norm_num
  have he' : (B*L^(-2 : ℝ))^(5/4 : ℝ) = B^(5/4 : ℝ)*L^(-5/2 : ℝ) := by
    rw [Real.mul_rpow hB (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
    congr 1
    norm_num
  rw [he, he'] at hy
  have hh := mul_le_mul_of_nonneg_right hκp (Real.rpow_nonneg hs (5/4 : ℝ))
  have hh' : 0 ≤ B^(5/4 : ℝ)*L^(-5/2 : ℝ) := by positivity
  change _ ≤ κ*s^(5/4 : ℝ) + B^(5/4 : ℝ)*L^(-5/2 : ℝ)
  exact h₁.trans (hy.trans (by
    linarith [mul_nonneg hκ.le (Real.rpow_nonneg hs (5/4 : ℝ))]))

end SigmaModel.PairTrace
