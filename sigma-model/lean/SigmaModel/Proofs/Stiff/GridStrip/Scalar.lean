module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strip bound at one entry (towards `GridStrip`)

P2:L2935–2940. With `Z = (θ K' - S) - (θ K̄' - S̄)` and `T = S - S̄`, one has
`θ (K' - K̄') = Z + T`. The first term is small in `b` and decays from the cuts, so its geometric
mean gives the broad strip; the second is bounded by the two grid comparisons.
-/

public section

namespace SigmaModel.GridStrip

/-- The final combination of the three strip estimates. -/
private theorem combine {Δ T Z θ A E C₃ C₄ L u d α cK : ℝ}
    (hθ : 1 / 2 ≤ θ) (hL : 1 ≤ L) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hEL : E ≤ L)
    (hA : A = 2 * (1 + C₄)) (hE : E = 4 * C₃ + 1)
    (hΔ : θ * Δ = Z + T)
    (hZ : |Z| ≤ 1 / L * Real.exp (-α * u / L) * Real.exp (-cK * d))
    (hT : |T| ≤ C₄ / L * Real.exp (-α * u / L) * Real.exp (-cK * d) +
      A / L * (C₃ * (1 + E / L)) * Real.exp (-α * u) * Real.exp (-cK * d)) :
    |Δ| ≤ A / L * (Real.exp (-α * u / L) + E * Real.exp (-α * u)) * Real.exp (-cK * d) := by
  have hL0 : 0 < L := by linarith
  have hθ0 : 0 < θ := by linarith
  have h1 : |Δ| ≤ 2 * (|Z| + |T|) := by
    have h : θ * |Δ| ≤ |Z| + |T| := by
      calc θ * |Δ| = |θ * Δ| := by rw [abs_mul, abs_of_pos hθ0]
        _ ≤ _ := by rw [hΔ]; exact abs_add_le _ _
    have h' := mul_le_mul_of_nonneg_right hθ (abs_nonneg Δ)
    linarith
  have h2 : 2 * (C₃ * (1 + E / L)) ≤ E := by
    have h3 : E / L ≤ 1 := (div_le_one hL0).mpr hEL
    have h4 := mul_le_mul_of_nonneg_left (show 1 + E / L ≤ 2 by linarith) hC₃
    linarith
  revert hZ hT
  generalize Real.exp (-α * u / L) = X
  generalize hY : Real.exp (-α * u) = Y
  generalize hW : Real.exp (-cK * d) = W
  intro hZ hT
  have hY0 : 0 ≤ Y := hY ▸ Real.exp_nonneg _
  have hW0 : 0 ≤ W := hW ▸ Real.exp_nonneg _
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ A / L * Y * W by positivity)
  have e : A / L * (X + E * Y) * W =
      2 * (1 / L * X * W) + 2 * (C₄ / L * X * W) + A / L * Y * W * E := by
    rw [hA]
    ring
  have e' : A / L * (C₃ * (1 + E / L)) * Y * W * 2 =
      A / L * Y * W * (2 * (C₃ * (1 + E / L))) := by ring
  linarith

/-- The geometric mean of a bound small in `b` and a bound decaying from the cuts. -/
private theorem geometric_mean {Z C₅ M b L u d α cK : ℝ} (hC₅ : 0 ≤ C₅) (hb : 0 < b)
    (hL : 0 < L) (hcK : 0 ≤ cK) (hd : 0 ≤ d) (hbig : C₅ * M * L ^ 2 ≤ b)
    (h1 : |Z| ≤ C₅ / b * Real.exp (-4 * cK * d))
    (h2 : |Z| ≤ M * Real.exp (-(2 * α) * u / L)) :
    |Z| ≤ 1 / L * Real.exp (-α * u / L) * Real.exp (-cK * d) := by
  have hR : 0 ≤ 1 / L * Real.exp (-α * u / L) * Real.exp (-cK * d) := by positivity
  refine abs_le_of_sq_le_sq ?_ hR
  have h := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  rw [abs_mul_abs_self, ← sq] at h
  refine h.trans ?_
  have hsmall : C₅ / b * M ≤ (1 / L) ^ 2 := by
    rw [div_mul_eq_mul_div, div_pow, one_pow, div_le_div_iff₀ hb (by positivity)]
    linarith
  have hexp : Real.exp (-4 * cK * d) * Real.exp (-(2 * α) * u / L) ≤
      Real.exp (-α * u / L) ^ 2 * Real.exp (-cK * d) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    have e : -(2 * α) * u / L = -α * u / L + -α * u / L := by ring
    have := mul_nonneg hcK hd
    linarith
  have h' := mul_le_mul hsmall hexp (by positivity) (by positivity)
  calc C₅ / b * Real.exp (-4 * cK * d) * (M * Real.exp (-(2 * α) * u / L))
      = C₅ / b * M * (Real.exp (-4 * cK * d) * Real.exp (-(2 * α) * u / L)) := by ring
    _ ≤ (1 / L) ^ 2 * (Real.exp (-α * u / L) ^ 2 * Real.exp (-cK * d) ^ 2) := h'
    _ = _ := by ring

/-- The crude bound of `T` by the slowest decay from the cuts. -/
private theorem crude_bound {T A E C₃ C₄ L u d α cK : ℝ} (hL : 2 ≤ L) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hα : 0 ≤ α) (hu : 0 ≤ u) (hcK : 0 ≤ cK)
    (hd : 0 ≤ d)
    (hT : |T| ≤ C₄ / L * Real.exp (-(2 * α) * u / L) * Real.exp (-cK * d) +
      A / L * (C₃ * (1 + E / L)) * Real.exp (-α * u) * Real.exp (-cK * d)) :
    |T| ≤ (C₄ + A * C₃ * (1 + E)) * Real.exp (-(2 * α) * u / L) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hW : Real.exp (-cK * d) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hcK hd]
  have hY : Real.exp (-α * u) ≤ Real.exp (-(2 * α) * u / L) := by
    rw [Real.exp_le_exp, le_div_iff₀ hL0]
    nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg hα hu)]
  revert hY hT
  generalize Real.exp (-(2 * α) * u / L) = X
  intro hT hY
  have hX : 0 ≤ X := (Real.exp_nonneg _).trans hY
  have h3 : C₄ / L * X * Real.exp (-cK * d) ≤ C₄ * X := by
    refine (mul_le_of_le_one_right (by positivity) hW).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_self hC₄ hL1) hX
  have h4 : A / L * (C₃ * (1 + E / L)) * Real.exp (-α * u) * Real.exp (-cK * d) ≤
      A * C₃ * (1 + E) * X := by
    refine (mul_le_of_le_one_right (by positivity) hW).trans ?_
    refine (mul_le_mul (mul_le_mul (div_le_self hA hL1) (mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_self hE hL1) 1) hC₃) (by positivity) hA) hY
      (Real.exp_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [add_mul]
  exact hT.trans (add_le_add h3 h4)

/-- The strip bound of the output at one entry, from the estimates of its four parts. -/
theorem entry_bound {θ K' Kb S S₀ Sb A E C₃ C₄ CI Cs C_L b L u d α cK aH : ℝ}
    (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ ≤ 2) (hL : 2 ≤ L) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hCI : 0 ≤ CI) (hCs : 0 ≤ Cs) (hCL : 0 ≤ C_L) (hA : A = 2 * (1 + C₄))
    (hE : E = 4 * C₃ + 1) (hEL : E ≤ L) (hb : 0 < b)
    (hbig : C_L * (1 + Cs) * (2 * CI + C₄ + A * C₃ * (1 + E)) * L ^ 2 ≤ b)
    (hα : 0 ≤ α) (hcK : 0 ≤ cK) (hu : 0 ≤ u) (hd : 0 ≤ d) (haH0 : 0 ≤ aH)
    (haH : 2 * α / L ≤ aH)
    (hS1 : |S - S₀| ≤ A / L * (C₃ * (1 + E / L)) * Real.exp (-α * u) * Real.exp (-cK * d))
    (hS2 : |S₀ - Sb| ≤ C₄ / L * Real.exp (-(2 * α) * u / L) * Real.exp (-cK * d))
    (hZ : |θ * K' - S| ≤ C_L / b * Real.exp (-4 * cK * d))
    (hEb : |θ * Kb - Sb| ≤ C_L / b * Cs * Real.exp (-4 * cK * d))
    (hH : |K' - Kb| ≤ CI * Real.exp (-aH * (u + d))) :
    |K' - Kb| ≤ A / L * (Real.exp (-α * u / L) + E * Real.exp (-α * u)) *
      Real.exp (-cK * d) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hθ0 : 0 < θ := by linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hTb : |S - Sb| ≤ C₄ / L * Real.exp (-(2 * α) * u / L) * Real.exp (-cK * d) +
      A / L * (C₃ * (1 + E / L)) * Real.exp (-α * u) * Real.exp (-cK * d) := by
    have h := abs_add_le (S₀ - Sb) (S - S₀)
    rw [sub_add_sub_cancel'] at h
    exact h.trans (add_le_add hS2 hS1)
  have hZ1 : |(θ * K' - S) - (θ * Kb - Sb)| ≤
      C_L * (1 + Cs) / b * Real.exp (-4 * cK * d) := by
    refine (abs_sub _ _).trans ((add_le_add hZ hEb).trans_eq ?_)
    ring
  have hZ2 : |(θ * K' - S) - (θ * Kb - Sb)| ≤
      (2 * CI + C₄ + A * C₃ * (1 + E)) * Real.exp (-(2 * α) * u / L) := by
    have h1 : |K' - Kb| ≤ CI * Real.exp (-(2 * α) * u / L) := by
      refine hH.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCI)
      have h := mul_le_mul_of_nonneg_right haH hu
      have e : -(2 * α) * u / L = -(2 * α / L * u) := by ring
      nlinarith [mul_nonneg haH0 hd]
    have h2 := crude_bound hL hA0 hE0 hC₃ hC₄ hα hu hcK hd hTb
    have he : (θ * K' - S) - (θ * Kb - Sb) = θ * (K' - Kb) - (S - Sb) := by ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hθ0]
    have h3 := mul_le_mul hθ2 h1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hZb := geometric_mean (α := α) (u := u) (d := d) (mul_nonneg hCL (by linarith)) hb
    hL0 hcK hd hbig hZ1 hZ2
  refine combine hθ1 hL1 hC₃ hC₄ hEL hA hE (T := S - Sb) (by ring) hZb (hTb.trans ?_)
  refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (div_nonneg hC₄ hL0.le)) (Real.exp_nonneg _)) le_rfl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu) hL0.le

end SigmaModel.GridStrip
