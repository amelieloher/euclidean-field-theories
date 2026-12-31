module

public import SigmaModel.Proofs.Point.FreeHeat.Marginal
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Choice of a finite exponential weight for PointFreeHeatApprox (survey §3.3,
L7458–L7463 and L7482–L7488). -/

public section

open Filter
open scoped Topology

namespace SigmaModel.FreeHeat

/-- At fixed inverse temperature, the weight can be fixed so its collar gain
beats the density cost by one exponential in the side length. -/
theorem weight_gain {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) {m : ℕ} (hm : 0 < m) :
    let α := (16 * β + 1) / κ
    let δ := 1 - Real.exp (-(16 * β + 1))
    0 < Real.exp (α * (κ * m)) - 1 ∧
      Real.sqrt (Real.exp (32 * β * m)) /
          (Real.exp (α * (κ * m)) - 1) ≤ Real.exp (-(m : ℝ)) / δ := by
  dsimp only
  have h₁ : 0 < 16 * β + 1 := by positivity
  have hd : 0 < 1 - Real.exp (-(16 * β + 1)) := by
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show -(16 * β + 1) < 0 by linarith))
  have he : (16 * β + 1) / κ * (κ * m) = (16 * β + 1) * m := by
    field_simp
  rw [he]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < Real.exp ((16 * β + 1) * m) - 1 := by
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show 0 < (16 * β + 1) * (m : ℝ) by positivity))
  refine ⟨hpos, ?_⟩
  have hden : (1 - Real.exp (-(16 * β + 1))) *
      Real.exp ((16 * β + 1) * m) ≤ Real.exp ((16 * β + 1) * m) - 1 := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    have h : 1 ≤ Real.exp (-(16 * β + 1) + (16 * β + 1) * m) := by
      simpa only [Real.exp_zero] using
        (Real.exp_le_exp.mpr (show 0 ≤ -(16 * β + 1) + (16 * β + 1) * (m : ℝ) by
          nlinarith [mul_nonneg h₁.le (sub_nonneg.mpr hm')]))
    linarith
  calc
    _ ≤ Real.sqrt (Real.exp (32 * β * m)) /
        ((1 - Real.exp (-(16 * β + 1))) * Real.exp ((16 * β + 1) * m)) := by
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden
    _ = _ := by
      have hsq : Real.sqrt (Real.exp (32 * β * m)) = Real.exp (16 * β * m) := by
        apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_nonneg _)).mp
        rw [Real.sq_sqrt (Real.exp_nonneg _), pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [hsq, mul_comm (1 - Real.exp (-(16 * β + 1))), ← div_div, ← Real.exp_sub]
      congr 2
      ring

/-- Multiplication by a fixed constant preserves the vanishing of the polynomial
times the collar exponential. -/
theorem error_tendsto (K : ℝ) :
    Tendsto (fun m : ℕ => K * ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ)))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, mul_zero] using h.const_mul K

end SigmaModel.FreeHeat
