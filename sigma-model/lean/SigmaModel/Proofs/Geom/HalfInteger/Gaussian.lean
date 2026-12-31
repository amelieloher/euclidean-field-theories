module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Shifted Gaussian inequality, P2:L3968. -/

public section

open MeasureTheory

namespace SigmaModel.HalfInteger

private theorem half_cosKernel_le (a : ℝ) (ha : 0 < a) :
    HurwitzZeta.cosKernel (↑(1 / 2 : ℝ)) a ≤ 1 := by
  let f (n : ℕ) := 2 * Real.cos (2 * Real.pi * (1 / 2) * (n + 1)) *
    Real.exp (-Real.pi * (n + 1) ^ 2 * a)
  have h : HasSum f (HurwitzZeta.cosKernel (↑(1 / 2 : ℝ)) a - 1) :=
    HurwitzZeta.hasSum_nat_cosKernel₀ (1 / 2) ha
  have hi : Function.Injective (fun n : ℕ => 2 * n) := by
    intro x y hxy
    change 2 * x = 2 * y at hxy
    omega
  have hj : Function.Injective (fun n : ℕ => 2 * n + 1) := by
    intro x y hxy
    change 2 * x + 1 = 2 * y + 1 at hxy
    omega
  have he := h.summable.comp_injective hi
  have ho := h.summable.comp_injective hj
  simp only [Function.comp_def] at he ho
  have hpair (n : ℕ) : f (2 * n) + f (2 * n + 1) ≤ 0 := by
    have h1 : 2 * Real.pi * (1 / 2) * ((↑(2 * n) : ℝ) + 1) =
        (n : ℝ) * (2 * Real.pi) + Real.pi := by push_cast; ring
    have h2 : 2 * Real.pi * (1 / 2) * ((↑(2 * n + 1) : ℝ) + 1) =
        (n + 1 : ℝ) * (2 * Real.pi) := by push_cast; ring
    dsimp [f]
    rw [h1, h2, Real.cos_nat_mul_two_pi_add_pi]
    have hcos := Real.cos_nat_mul_two_pi (n + 1)
    push_cast at hcos
    rw [hcos]
    have hle : Real.exp (-Real.pi * ((↑(2 * n + 1) : ℝ) + 1) ^ 2 * a) ≤
        Real.exp (-Real.pi * ((↑(2 * n) : ℝ) + 1) ^ 2 * a) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ ha.le
      apply mul_le_mul_of_nonpos_left _ (by linarith [Real.pi_pos])
      push_cast
      nlinarith
    linarith
  have hle := (he.add ho).tsum_le_tsum hpair summable_zero
  rw [he.tsum_add ho, tsum_even_add_odd he ho, h.tsum_eq, tsum_zero] at hle
  linarith

/-- The half-shifted Gaussian lattice sum is no larger than its continuum integral. -/
theorem gaussian_half_sum_le (b : ℝ) (hb : 0 < b) :
    Summable (fun n : ℤ => Real.exp (-b * ((n : ℝ) + 1 / 2) ^ 2)) ∧
      (∑' n : ℤ, Real.exp (-b * ((n : ℝ) + 1 / 2) ^ 2)) ≤
        ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
  let a := b / Real.pi
  have ha : 0 < a := div_pos hb Real.pi_pos
  have hh := HurwitzZeta.hasSum_int_evenKernel (1 / 2) ha
  have h : HasSum (fun n : ℤ => Real.exp (-b * ((n : ℝ) + 1 / 2) ^ 2))
      (HurwitzZeta.evenKernel (↑(1 / 2 : ℝ)) a) := by
    refine hh.congr_fun fun n => ?_
    congr 1
    dsimp [a]
    field_simp
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq, HurwitzZeta.evenKernel_functional_equation, integral_gaussian]
  have hcos := half_cosKernel_le (1 / a) (by positivity)
  calc
    1 / a ^ (1 / 2 : ℝ) * HurwitzZeta.cosKernel (↑(1 / 2 : ℝ)) (1 / a) ≤
        1 / a ^ (1 / 2 : ℝ) := mul_le_of_le_one_right (by positivity) hcos
    _ = Real.sqrt (Real.pi / b) := by
      rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]

end SigmaModel.HalfInteger
