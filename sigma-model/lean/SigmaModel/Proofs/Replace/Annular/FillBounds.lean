module

public import SigmaModel.Statements.Replace.Filling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Algebra of the two simultaneous filling estimates, P2:L1437–1443. -/

public section

namespace SigmaModel.Replace

open Compact

theorem fill_factor {t l S j : ℝ} (ht : 0 < t) (hl : 0 < l) (hS : 0 ≤ S)
    (hj : 1 < j) (h : t*l^(2-j) ≤ 1) :
    t*(l^(1/j)*S^(1-1/j)) ≤ (l*t*S)^(1-1/j) := by
  have hjp : 0 < j := by linarith
  have hi : 0 ≤ 1/j := by positivity
  have hre : 0 ≤ 1-1/j := by
    rw [sub_nonneg, div_le_iff₀ hjp, one_mul]; linarith
  have hfac : (t*l^(2-j))^(1/j) ≤ 1 :=
    Real.rpow_le_one (by positivity) h hi
  have heq : (t*l^(2-j))^(1/j)*(l*t*S)^(1-1/j) =
      t*(l^(1/j)*S^(1-1/j)) := by
    rw [Real.mul_rpow ht.le (by positivity), ← Real.rpow_mul hl.le,
      Real.mul_rpow (by positivity) hS, Real.mul_rpow hl.le ht.le]
    calc
      _ = (t^(1/j)*t^(1-1/j))*(l^((2-j)*(1/j))*l^(1-1/j))*S^(1-1/j) := by ring
      _ = _ := by
        rw [← Real.rpow_add ht, ← Real.rpow_add hl,
          show 1/j+(1-1/j) = (1:ℝ) by ring, Real.rpow_one,
          show (2-j)*(1/j)+(1-1/j) = 1/j by field_simp; ring]
        ring
  rw [← heq]
  exact mul_le_of_le_one_left (by positivity) hfac

theorem fill_power_normalized {C t l m S j H X u : ℝ}
    (hC : 0 < C) (ht : 0 < t) (hl : 0 < l) (hm : 0 ≤ m) (hm' : m ≤ 3*l)
    (hS : 0 ≤ S) (hj : 1 < j) (hH : 0 < H) (hX : 0 ≤ X)
    (hu : 0 < u)
    (htrace : l*t*S ≤ H*(u+X)) (hfac : t*l^(2-j) ≤ 1) :
    t*(C*min (m*S) (m^(1/j)*S^(1-1/j))) ≤ 3*C*H*(u+X) ∧
    t*(C*min (m*S) (m^(1/j)*S^(1-1/j))) ≤
      3*C*H^(1-1/j)*(u^(1-1/j)+X^(1-1/j)) := by
  have hjp : 0 < j := by linarith
  have hi : 0 ≤ 1/j := by positivity
  have hi1 : 1/j ≤ 1 := (div_le_iff₀ hjp).mpr (by linarith)
  have hre : 0 ≤ 1-1/j := sub_nonneg.mpr hi1
  constructor
  · calc
      _ ≤ t*(C*(m*S)) := by gcongr; exact min_le_left _ _
      _ ≤ 3*C*(l*t*S) := by nlinarith [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ t*C*S)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left htrace (by positivity : 0 ≤ 3*C)]
  · have hmp : m^(1/j) ≤ 3*l^(1/j) := calc
      _ ≤ (3*l)^(1/j) := Real.rpow_le_rpow hm hm' hi
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hl.le]
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hi1
    calc
      _ ≤ t*(C*(m^(1/j)*S^(1-1/j))) := by gcongr; exact min_le_right _ _
      _ ≤ 3*C*(t*(l^(1/j)*S^(1-1/j))) := by
        nlinarith [mul_le_mul_of_nonneg_right hmp (by positivity : 0 ≤ t*C*S^(1-1/j))]
      _ ≤ 3*C*(l*t*S)^(1-1/j) := by gcongr; exact fill_factor ht hl hS hj hfac
      _ ≤ 3*C*(H*(u+X))^(1-1/j) := by gcongr
      _ = 3*C*H^(1-1/j)*(u+X)^(1-1/j) := by rw [Real.mul_rpow hH.le (by positivity)]; ring
      _ ≤ _ := by gcongr; exact Real.rpow_add_le_add_rpow hu.le hX hre (by linarith)

end SigmaModel.Replace
