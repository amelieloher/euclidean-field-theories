module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SmallFine, helper: the numerical inequalities of Steps 2 and 3 (note:1511-1513)

With `x = log α`, `s = α^{-1/2}`, `θ = s x^{D+2}`, `d ≤ C_d x^D`: the bound `B` of `|(g'U)_f|` is at most
`s x^{2D+3}`, and `s⁻¹ (π/2) s x^{2D+3} ≤ x^{2D+7}`.
-/

@[expose] public section

namespace YMFlow.M1.SmallFine

theorem rpow_two_D (x D : ℝ) (hx : 0 < x) : x ^ D * x ^ (D + 2) = x ^ (2 * D + 2) := by
  rw [← Real.rpow_add hx]; ring_nf

theorem num_B {b CG Cd x D s d : ℝ} (hb : 0 ≤ b) (hCG : 0 ≤ CG) (hx : 2 ≤ x) (hD : 0 ≤ D)
    (hs : 0 ≤ s) (hd : d ≤ Cd * x ^ D)
    (hK1 : (3 * (8 * b + 1) + CG) * Cd + 2 ≤ x) :
    (8 * b + 1) * (3 * d * (s * x ^ (D + 2))) + (s * x ^ (D + 2) + CG * d * (s * x ^ (D + 2))) +
        s * x ^ D ≤ s * x ^ (2 * D + 3) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have e1 : x ^ (D + 2) ≤ x ^ (2 * D + 2) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e2 : x ^ D ≤ x ^ (2 * D + 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e3 : x ^ (2 * D + 3) = x ^ (2 * D + 2) * x := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  have e4 : x ^ D * x ^ (D + 2) = x ^ (2 * D + 2) := rpow_two_D x D hx0
  have hT : 0 ≤ x ^ (2 * D + 2) := by positivity
  have hxD : 0 ≤ x ^ D := by positivity
  have hxD2 : 0 ≤ x ^ (D + 2) := by positivity
  have h1 : d * (s * x ^ (D + 2)) ≤ Cd * s * x ^ (2 * D + 2) := by
    calc d * (s * x ^ (D + 2)) ≤ (Cd * x ^ D) * (s * x ^ (D + 2)) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ = Cd * s * (x ^ D * x ^ (D + 2)) := by ring
      _ = Cd * s * x ^ (2 * D + 2) := by rw [e4]
  have hexp : (8 * b + 1) * (3 * d * (s * x ^ (D + 2))) + (s * x ^ (D + 2) + CG * d * (s * x ^ (D + 2))) =
      (3 * (8 * b + 1) + CG) * (d * (s * x ^ (D + 2))) + s * x ^ (D + 2) := by ring
  rw [hexp, e3]
  have h2 : (3 * (8 * b + 1) + CG) * (d * (s * x ^ (D + 2))) ≤
      (3 * (8 * b + 1) + CG) * (Cd * s * x ^ (2 * D + 2)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : s * x ^ (D + 2) ≤ s * x ^ (2 * D + 2) := mul_le_mul_of_nonneg_left e1 hs
  have h4 : s * x ^ D ≤ s * x ^ (2 * D + 2) := mul_le_mul_of_nonneg_left e2 hs
  have h5 : s * x ^ (2 * D + 2) * ((3 * (8 * b + 1) + CG) * Cd + 2) ≤ s * x ^ (2 * D + 2) * x :=
    mul_le_mul_of_nonneg_left hK1 (by positivity)
  nlinarith

theorem num_fin2 {x D s : ℝ} (hx : 2 ≤ x) (hs : 0 < s) :
    s⁻¹ * (Real.pi / 2) * (s * x ^ (2 * D + 3)) ≤ x ^ (2 * D + 7) := by
  have hx0 : 0 < x := by linarith
  have e : x ^ (2 * D + 7) = x ^ (2 * D + 3) * x ^ 4 := by
    rw [show (2 * D + 7 : ℝ) = (2 * D + 3) + (4 : ℕ) by push_cast; ring, Real.rpow_add hx0,
      Real.rpow_natCast]
  have h4 : Real.pi / 2 ≤ x ^ 4 := by
    have := Real.pi_le_four
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 4]
  have hp : 0 ≤ x ^ (2 * D + 3) := by positivity
  calc s⁻¹ * (Real.pi / 2) * (s * x ^ (2 * D + 3)) = (Real.pi / 2) * x ^ (2 * D + 3) := by
        field_simp
    _ ≤ x ^ 4 * x ^ (2 * D + 3) := mul_le_mul_of_nonneg_right h4 hp
    _ = _ := by rw [e]; ring

/-- `α θ² = x^{2D+4}` for `θ = α^{-1/2} x^{D+2}` and `x > 0`. -/
theorem alpha_theta_sq {α x D : ℝ} (hα : 0 < α) (hx : 0 < x) :
    α * (α ^ (-(1 / 2 : ℝ)) * x ^ (D + 2)) ^ 2 = x ^ (2 * D + 4) := by
  have h1 : (α ^ (-(1 / 2 : ℝ))) ^ 2 = α⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]
    rw [show (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = -1 by push_cast; ring, Real.rpow_neg_one]
  have h2 : (x ^ (D + 2)) ^ 2 = x ^ (2 * D + 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1; push_cast; ring
  rw [mul_pow, h1, h2]
  field_simp

theorem rpow_pow4 {x : ℝ} (D : ℝ) (hx : 0 ≤ x) : (x ^ D) ^ 4 = x ^ (4 * D) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

end YMFlow.M1.SmallFine
