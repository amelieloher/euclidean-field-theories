module

public import SigmaModel.Statements.Cluster.Profile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar wave filter

`ScreenWaveFilter`, u.s1415.filter, L6051–L6054.

-/

public section

open MeasureTheory

namespace SigmaModel

theorem ScreenWaveFilter.proof : ScreenWaveFilter.Stmt := by
  refine ⟨8, by norm_num, fun β r₀ z hβ hr hz => ?_⟩
  set a := r₀ * Real.sqrt (z / β) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ^ 2 = r₀ ^ 2 * z / β := by
    rw [ha, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hR : screenResolvent β r₀ z = (1 + a ^ 2)⁻¹ := by rw [ha2]; rfl
  have hQ : screenWaveFilter β r₀ z = ∫ t in (0 : ℝ)..1, Real.cos (t * a) := by
    unfold screenWaveFilter; congr 1; funext t; rw [ha]; ring_nf
  have hQa : a * screenWaveFilter β r₀ z = Real.sin a := by
    rw [hQ, intervalIntegral.mul_integral_comp_mul_right]; simp
  set Q := screenWaveFilter β r₀ z
  have hQ1 : |Q| ≤ 1 := by
    rw [hQ]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
      (f := fun t => Real.cos (t * a)) fun t _ => Real.abs_cos_le_one _
    simpa using this
  obtain ⟨hQl, hQu⟩ := abs_le.mp hQ1
  dsimp only
  rw [hR]
  have hp : 0 < 1 + a ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ hp]
    have : (a * Q) ^ 2 ≤ 1 := by rw [hQa]; exact Real.sin_sq_le_one a
    nlinarith
  · rw [div_inv_eq_mul, show 8 * r₀ ^ 2 * z / β = 8 * a ^ 2 by rw [ha2]; ring]
    rcases le_total a 1 with h1 | h1
    · -- 0 ≤ 1 - Q ≤ a²/2
      have h2 : 1 - Q ≤ a ^ 2 / 2 := by
        rcases ha0.eq_or_lt with h0 | h0
        · have : Q = 1 := by rw [hQ, ← h0]; simp
          rw [this, ← h0]; norm_num
        · have := Real.sin_gt_sub_cube h0
          have h3 : a * (1 - Q) < a * (a ^ 2 / 2) := by nlinarith [pow_pos h0 3]
          exact (lt_of_mul_lt_mul_left h3 h0.le).le
      have h3 : 0 ≤ 1 - Q := by linarith
      have h4 : (1 - Q) ^ 2 ≤ (a ^ 2 / 2) ^ 2 := pow_le_pow_left₀ h3 h2 2
      have h5 : a ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
    · have h2 : (1 - Q) ^ 2 ≤ 4 := by nlinarith
      have h3 : 1 ≤ a ^ 2 := by nlinarith
      nlinarith

end SigmaModel
