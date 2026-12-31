module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Absorption of power estimates (P2:L1315–1317)
Scalar inequalities for the normalized comparison energy.
-/

public section

namespace SigmaModel.Replace.Compare

/-- Invert a sublinear power bound on a nonnegative quantity. -/
theorem le_rpow_of_le_mul_rpow {x k r : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hr : r < 1) (h : x ≤ k * x ^ r) : x ≤ k ^ (1 / (1-r)) := by
  rcases hx.eq_or_lt with hzero | hx
  · rw [← hzero]
    positivity
  have hp : 0 < x ^ r := Real.rpow_pos_of_pos hx _
  have h' : x ^ (1-r) ≤ k := by
    rw [Real.rpow_sub hx, Real.rpow_one, div_le_iff₀ hp]
    exact h
  have h'' := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) h'
    (show 0 ≤ 1 / (1-r) by positivity)
  rw [← Real.rpow_mul hx.le, show (1-r) * (1/(1-r)) = 1 by
    exact mul_one_div_cancel (by linarith : 1-r ≠ 0), Real.rpow_one] at h''
  exact h''

/-- A normalized comparison inequality with either of the two counting exponents. -/
theorem absorb_normalized {a D F : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ B : ℝ, 0 < B ∧
      ∀ x e t : ℝ, 0 ≤ x → 0 ≤ e → 0 ≤ t → t ≤ 1 →
        (∀ r : ℝ, r = 1/2 ∨ r = 2/5 →
          a*x ≤ D*e*x^(1/2:ℝ) + F*t*x^r →
            x ≤ B * (e^2 + t^(5/3:ℝ))) := by
  let d := 2*D/a
  let f := 2*F/a
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hf : 0 ≤ f := by dsimp [f]; positivity
  let B := 1 + d^2 + f^2 + f^(5/3:ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro x e t hx he ht ht1 r hr h
  have ht5 : 0 ≤ t^(5/3:ℝ) := Real.rpow_nonneg ht _
  by_cases hleft : a*x ≤ 2*(D*e*x^(1/2:ℝ))
  · have hxe : x ≤ (d*e)^(1/(1-(1/2:ℝ))) := by
      apply le_rpow_of_le_mul_rpow hx (mul_nonneg hd he) (by norm_num)
      dsimp [d]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith
    norm_num at hxe
    rw [mul_pow] at hxe
    calc
      x ≤ d^2 * e^2 := hxe
      _ ≤ B * (e^2 + t^(5/3:ℝ)) := by
        gcongr
        · dsimp [B]; linarith [sq_nonneg f, Real.rpow_nonneg hf (5/3:ℝ)]
        · linarith
  · have hright : a*x ≤ 2*(F*t*x^r) := by linarith
    have hxt : x ≤ (f*t)^(1/(1-r)) := by
      apply le_rpow_of_le_mul_rpow hx (mul_nonneg hf ht) (by rcases hr with rfl | rfl <;>
        norm_num)
      dsimp [f]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith
    rcases hr with rfl | rfl
    · have hxt' : x ≤ f^2 * t^2 := by
        norm_num at hxt
        rw [mul_pow] at hxt
        exact hxt
      have ht' : t^2 ≤ t^(5/3:ℝ) := by
        rcases ht.eq_or_lt with hzero | hpos
        · simp [← hzero, Real.zero_rpow (by norm_num : (5/3:ℝ) ≠ 0)]
        · rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hpos ht1 (by norm_num)
      calc
        x ≤ f^2 * t^2 := hxt'
        _ ≤ B * (e^2+t^(5/3:ℝ)) := by
          gcongr
          · dsimp [B]; linarith [sq_nonneg d, Real.rpow_nonneg hf (5/3:ℝ)]
          · exact ht'.trans (le_add_of_nonneg_left (sq_nonneg e))
    · norm_num at hxt
      rw [Real.mul_rpow hf ht] at hxt
      calc
        x ≤ f^(5/3:ℝ) * t^(5/3:ℝ) := hxt
        _ ≤ B * (e^2+t^(5/3:ℝ)) := by
          gcongr
          · dsimp [B]; linarith [sq_nonneg d, sq_nonneg f]
          · linarith [sq_nonneg e]

end SigmaModel.Replace.Compare
