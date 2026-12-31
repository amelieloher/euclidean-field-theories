module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Observation cost in the parent frame

For `LiftFlatScore`, this is the normalized-mean comparison from L3892–L3898.
Each block has just one parent, so the radial component can be eliminated before
differentiating.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- After subtracting the observation quadratic, the block cost has a fourth-order
factor in the chart scale. The remaining denominators stay positive near the pole. -/
theorem cost_defect (v z : E) (t h : ℝ) (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (ha : 0 < 1 + t ^ 2 * h) :
    let a := 1 + t ^ 2 * h
    let m := a • v + t • z
    let N := ‖m‖
    let J := 2 * h + t ^ 2 * h ^ 2 + ‖z‖ ^ 2
    1 - inner ℝ v (N⁻¹ • m) - t ^ 2 * ‖z‖ ^ 2 / 2 =
      -(t ^ 4) * ‖z‖ ^ 2 * (J + J / (N + 1) + N * h) / (2 * N * (N + a)) := by
  dsimp only
  let a := 1 + t ^ 2 * h
  let m := a • v + t • z
  let N := ‖m‖
  let J := 2 * h + t ^ 2 * h ^ 2 + ‖z‖ ^ 2
  change 1 - inner ℝ v (N⁻¹ • m) - t ^ 2 * ‖z‖ ^ 2 / 2 =
    -(t ^ 4) * ‖z‖ ^ 2 * (J + J / (N + 1) + N * h) / (2 * N * (N + a))
  have hm : inner ℝ v m = a := by
    simp [m, inner_add_right, real_inner_smul_right, hz, hv]
  have hN : 0 < N := by
    apply norm_pos_iff.mpr
    intro he
    rw [he, inner_zero_right] at hm
    exact ha.ne' hm.symm
  have hN_sq : N ^ 2 = a ^ 2 + t ^ 2 * ‖z‖ ^ 2 := by
    dsimp only [N, m]
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow]
    simp [real_inner_smul_left, real_inner_smul_right, hv, hz, sq_abs]
  have hN_one : (N - 1) * (N + 1) = t ^ 2 * J := by
    rw [mul_comm, ← sq_sub_sq, hN_sq]
    dsimp [a, J]
    ring
  have hN_a : (N - a) * (N + a) = t ^ 2 * ‖z‖ ^ 2 := by
    rw [mul_comm, ← sq_sub_sq, hN_sq]
    ring
  have hD : N * (N + a) - 2 = t ^ 2 * (J + J / (N + 1) + N * h) := by
    have h₁ : N - 1 = t ^ 2 * J / (N + 1) :=
      (eq_div_iff (by positivity)).2 hN_one
    have h₂ : N ^ 2 - 1 = t ^ 2 * J := by nlinarith only [hN_one]
    have h₃ : N * a - 1 = N - 1 + t ^ 2 * (N * h) := by dsimp [a]; ring
    calc
      N * (N + a) - 2 = (N ^ 2 - 1) + (N * a - 1) := by ring
      _ = _ := by rw [h₂, h₃, h₁]; ring
  have ha' : 0 < a := ha
  rw [real_inner_smul_right, hm, ← div_eq_inv_mul]
  have hb : 0 < N + a := add_pos hN ha'
  calc
    1 - a / N - t ^ 2 * ‖z‖ ^ 2 / 2 =
        ((N - a) * (N + a)) / (N * (N + a)) - t ^ 2 * ‖z‖ ^ 2 / 2 := by
      field_simp [hN.ne', hb.ne']
    _ = -(t ^ 2 * ‖z‖ ^ 2) * (N * (N + a) - 2) / (2 * N * (N + a)) := by
      rw [hN_a]
      field_simp [hN.ne', hb.ne']
      ring
    _ = _ := by rw [hD]; ring

end SigmaModel.LiftFlatScore
