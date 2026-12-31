module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One momentum of the diagram `I(s)`

Background for the integral `I(s)` of Lemma 20.12, paper `paper/phi44eps.tex`, lines 9135–9141 ("the derivative of `I(1)` in `α` is bounded"). The factor `e^{-x^α}/x^α` of one momentum and its
increment in `α` are bounded, for `3/2 ≤ α ≤ 8/5`, by the one function `x^{-9/5} e^{-x/2}`.
-/

public section

open Set

namespace Phi44Eps.Proofs.LowerDiagram

/-- `e^{-x^α}/x^α`. -/
@[expose] noncomputable def factor (α x : ℝ) : ℝ := Real.exp (-x ^ α) / x ^ α

/-- The dominating function `x^{-9/5} e^{-x/2}`. -/
@[expose] noncomputable def weight (x : ℝ) : ℝ := x ^ (-(9 / 5) : ℝ) * Real.exp (-(x / 2))

theorem factor_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ factor α x := by unfold factor; positivity

theorem weight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight x := by unfold weight; positivity

/-- `x³ e^{-x} ≤ 48 e^{-x/2}`. -/
private theorem cube_mul_exp_le {x : ℝ} (hx : 0 ≤ x) : x ^ 3 * Real.exp (-x) ≤ 48 * Real.exp (-(x / 2)) := by
  have h := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 3
  have h1 : x ^ 3 ≤ 48 * Real.exp (x / 2) := by
    norm_num [Nat.factorial] at h
    linarith
  calc _ ≤ 48 * Real.exp (x / 2) * Real.exp (-x) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `e^{-x^α}/x^α` with a further factor `m`: it is enough to bound `m` by `20 x^{-1/10}` for `x ≤ 1` and by `2x` for `x ≥ 1`. -/
private theorem mul_factor_le {α x m : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) (hx : 0 < x) (h1 : x ≤ 1 → m ≤ 20 * x ^ (-(1 / 10) : ℝ))
    (h2 : 1 ≤ x → m ≤ 2 * x) : m * factor α x ≤ 100 * weight x := by
  have hf := factor_nonneg α hx.le
  rcases le_total x 1 with h | h
  · have h3 : factor α x ≤ x ^ (-(8 / 5) : ℝ) := by
      rw [factor, div_eq_mul_inv, ← Real.rpow_neg hx.le]
      refine (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans ?_
      exact Real.rpow_le_rpow_of_exponent_ge hx h (by linarith [hα.2])
    have h4 : 1 / 2 ≤ Real.exp (-(x / 2)) := by linarith [Real.add_one_le_exp (-(x / 2))]
    calc m * factor α x ≤ 20 * x ^ (-(1 / 10) : ℝ) * x ^ (-(8 / 5) : ℝ) := mul_le_mul (h1 h) h3 hf (by positivity)
      _ = 20 * x ^ (-(17 / 10) : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num
      _ ≤ 20 * x ^ (-(9 / 5) : ℝ) := by gcongr 20 * ?_; exact Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num)
      _ ≤ 100 * (x ^ (-(9 / 5) : ℝ) * Real.exp (-(x / 2))) := by nlinarith [Real.rpow_pos_of_pos hx (-(9 / 5))]
  · have h3 : x ≤ x ^ α := by simpa using Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ α by linarith [hα.1])
    have h4 : factor α x ≤ Real.exp (-x) := by
      rw [factor]
      exact (div_le_self (Real.exp_pos _).le (h.trans h3)).trans (Real.exp_le_exp.2 (neg_le_neg h3))
    have h5 : 1 ≤ x ^ (-(9 / 5) : ℝ) * x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]
      exact Real.one_le_rpow h (by norm_num)
    calc m * factor α x ≤ 2 * x * Real.exp (-x) := mul_le_mul (h2 h) h4 hf (by positivity)
      _ ≤ 2 * x * Real.exp (-x) * (x ^ (-(9 / 5) : ℝ) * x ^ 2) := le_mul_of_one_le_right (by positivity) h5
      _ = 2 * x ^ (-(9 / 5) : ℝ) * (x ^ 3 * Real.exp (-x)) := by ring
      _ ≤ 2 * x ^ (-(9 / 5) : ℝ) * (48 * Real.exp (-(x / 2))) := mul_le_mul_of_nonneg_left (cube_mul_exp_le hx.le) (by positivity)
      _ ≤ 100 * (x ^ (-(9 / 5) : ℝ) * Real.exp (-(x / 2))) := by
        have : 0 < x ^ (-(9 / 5) : ℝ) * Real.exp (-(x / 2)) := by positivity
        linarith

theorem factor_le {α x : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) (hx : 0 < x) : factor α x ≤ 100 * weight x := by
  have h := mul_factor_le (m := 1) hα hx (fun h => ?_) (fun h => by linarith)
  · rwa [one_mul] at h
  · linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h (show (-(1 / 10) : ℝ) ≤ 0 by norm_num)]

private theorem hasDerivAt_factor {x : ℝ} (hx : 0 < x) (β : ℝ) :
    HasDerivAt (fun β => factor β x) (-(Real.log x * (x ^ β + 1) * factor β x)) β := by
  have h := (Real.hasStrictDerivAt_const_rpow hx β).hasDerivAt
  have hp := Real.rpow_pos_of_pos hx β
  have he : HasDerivAt (fun β => Real.exp (-x ^ β)) (Real.exp (-x ^ β) * -(x ^ β * Real.log x)) β := h.fun_neg.exp
  refine (he.div h hp.ne').congr_deriv ?_
  rw [factor]
  field_simp
  ring

private theorem deriv_le {β x : ℝ} (hβ : β ∈ Icc (3 / 2 : ℝ) (8 / 5)) (hx : 0 < x) : ‖-(Real.log x * (x ^ β + 1) * factor β x)‖ ≤ 5000 * weight x := by
  have hf := factor_nonneg β hx.le
  have hp := Real.rpow_pos_of_pos hx β
  rw [norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg hf, Real.norm_of_nonneg (show 0 ≤ x ^ β + 1 by positivity), Real.norm_eq_abs]
  rcases le_total x 1 with h | h
  · refine (mul_factor_le hβ hx (fun _ => ?_) fun h' => ?_).trans (by linarith [weight_nonneg hx.le])
    · have h1 := Real.log_le_rpow_div (inv_pos.2 hx).le (show (0 : ℝ) < 1 / 10 by norm_num)
      rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, Real.log_inv] at h1
      have h2 : x ^ β ≤ 1 := Real.rpow_le_one hx.le h (by linarith [hβ.1])
      rw [abs_of_nonpos (Real.log_nonpos hx.le h)]
      calc -Real.log x * (x ^ β + 1) ≤ x ^ (-(1 / 10) : ℝ) / (1 / 10) * 2 := by gcongr; linarith
        _ = _ := by ring
    · obtain rfl : x = 1 := le_antisymm h h'
      simp
  · have h1 : x ≤ x ^ β := by simpa using Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ β by linarith [hβ.1])
    have h2 : factor β x * x ^ β = Real.exp (-x ^ β) := div_mul_cancel₀ _ hp.ne'
    have h3 : 1 ≤ x ^ (-(9 / 5) : ℝ) * x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]
      exact Real.one_le_rpow h (by norm_num)
    rw [abs_of_nonneg (Real.log_nonneg h)]
    calc Real.log x * (x ^ β + 1) * factor β x ≤ x * (x ^ β + x ^ β) * factor β x := by
          gcongr
          · linarith [Real.log_le_sub_one_of_pos hx]
          · linarith
      _ = 2 * x * Real.exp (-x ^ β) := by rw [← h2]; ring
      _ ≤ 2 * x * Real.exp (-x) := by gcongr
      _ ≤ 2 * x * Real.exp (-x) * (x ^ (-(9 / 5) : ℝ) * x ^ 2) := le_mul_of_one_le_right (by positivity) h3
      _ = 2 * x ^ (-(9 / 5) : ℝ) * (x ^ 3 * Real.exp (-x)) := by ring
      _ ≤ 2 * x ^ (-(9 / 5) : ℝ) * (48 * Real.exp (-(x / 2))) := mul_le_mul_of_nonneg_left (cube_mul_exp_le hx.le) (by positivity)
      _ ≤ 5000 * (x ^ (-(9 / 5) : ℝ) * Real.exp (-(x / 2))) := by
        have : 0 < x ^ (-(9 / 5) : ℝ) * Real.exp (-(x / 2)) := by positivity
        linarith

/-- **The increment in `α`** of the factor of one momentum. -/
theorem abs_factor_sub_le {α x : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) (hx : 0 < x) :
    |factor α x - factor (3 / 2) x| ≤ 5000 * weight x * (α - 3 / 2) := by
  have h := (convex_Icc (3 / 2 : ℝ) (8 / 5)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun β => factor β x)
    (fun β _ => (hasDerivAt_factor hx β).hasDerivWithinAt) (fun β hβ => deriv_le hβ hx) ⟨le_rfl, by norm_num⟩ hα
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hα.1)] at h

/-- The product of three factors. -/
theorem abs_prod_sub_le {α x y z : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    |factor α x * factor α y * factor α z - factor (3 / 2) x * factor (3 / 2) y * factor (3 / 2) z| ≤
      150000000 * (weight x * weight y * weight z) * (α - 3 / 2) := by
  have h0 : (3 / 2 : ℝ) ∈ Icc (3 / 2 : ℝ) (8 / 5) := ⟨le_rfl, by norm_num⟩
  have hδ : 0 ≤ α - 3 / 2 := sub_nonneg.2 hα.1
  have wx := weight_nonneg hx.le
  have wy := weight_nonneg hy.le
  have wz := weight_nonneg hz.le
  have ay : |factor α y| ≤ 100 * weight y := (abs_of_nonneg (factor_nonneg α hy.le)).trans_le (factor_le hα hy)
  have az : |factor α z| ≤ 100 * weight z := (abs_of_nonneg (factor_nonneg α hz.le)).trans_le (factor_le hα hz)
  have bx : |factor (3 / 2) x| ≤ 100 * weight x := (abs_of_nonneg (factor_nonneg _ hx.le)).trans_le (factor_le h0 hx)
  have b_y : |factor (3 / 2) y| ≤ 100 * weight y := (abs_of_nonneg (factor_nonneg _ hy.le)).trans_le (factor_le h0 hy)
  have dx := abs_factor_sub_le hα hx
  have dy := abs_factor_sub_le hα hy
  have dz := abs_factor_sub_le hα hz
  have e : factor α x * factor α y * factor α z - factor (3 / 2) x * factor (3 / 2) y * factor (3 / 2) z =
      (factor α x - factor (3 / 2) x) * factor α y * factor α z + factor (3 / 2) x * (factor α y - factor (3 / 2) y) * factor α z +
        factor (3 / 2) x * factor (3 / 2) y * (factor α z - factor (3 / 2) z) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  calc _ ≤ 5000 * weight x * (α - 3 / 2) * (100 * weight y) * (100 * weight z) + 100 * weight x * (5000 * weight y * (α - 3 / 2)) * (100 * weight z) +
        100 * weight x * (100 * weight y) * (5000 * weight z * (α - 3 / 2)) := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs.LowerDiagram
