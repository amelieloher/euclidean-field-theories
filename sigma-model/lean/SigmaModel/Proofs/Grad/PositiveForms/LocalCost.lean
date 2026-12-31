module

public import SigmaModel.Proofs.Grad.PositiveForms.Moments

/-!
# Local absorption for GradVelocityPositiveForms
P2:L3437–3445. Keep the leading projected velocity and chord contributions,
and express all the remaining powers in terms of the local errors.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.GradVelocityPositiveForms

theorem add_rpow_bound {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  rcases le_total x y with h | h
  · calc
      _ ≤ (2 * y) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hp
      _ = 2 ^ p * y ^ p := Real.mul_rpow (by norm_num) hy
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  · calc
      _ ≤ (2 * x) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hp
      _ = 2 ^ p * x ^ p := Real.mul_rpow (by norm_num) hx
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem chord_integral {ρ : Ω → ℝ} {v : Ω → E} {u : E} {R W : ℝ}
    (hρ : ∀ z, 0 ≤ ρ z) (hm : MomentBound μ 5 ρ R)
    (hv : MomentBound μ 4 (fun z => v z - u) W) :
    Integrable (fun z => ρ z ^ (5 / 2 : ℝ) * ‖v z‖ ^ 2) μ ∧
    (∫ z, ρ z ^ (5 / 2 : ℝ) * ‖v z‖ ^ 2 ∂μ) ≤
      2 * R ^ (5 / 2 : ℝ) * ‖u‖ ^ 2 + 2 * R ^ (5 / 2 : ℝ) * W ^ 2 := by
  have hm' : MemLp ρ (5 : ℝ≥0∞) μ := hm.mem
  have hρ' := hm'.norm_rpow_div (ENNReal.ofReal (5 / 2 : ℝ))
  have hρ'' : MemLp (fun z => ρ z ^ (5 / 2 : ℝ)) 2 μ := by
    rw [← (by norm_num : ENNReal.ofReal 5 = 5), ← ENNReal.ofReal_div_of_pos (by norm_num),
      show (5 : ℝ) / (5 / 2 : ℝ) = 2 by norm_num,
      ENNReal.toReal_ofReal (by norm_num)] at hρ'
    simpa only [Real.norm_of_nonneg (hρ _), show ENNReal.ofReal 2 = 2 by norm_num]
      using hρ'
  have integrable_mul {f : Ω → E} (hf : MemLp f 4 μ) :
      Integrable (fun z => ρ z ^ (5 / 2 : ℝ) * ‖f z‖ ^ 2) μ := by
    have hf' := hf.norm_rpow_div (ENNReal.ofReal (2 : ℝ))
    rw [← (by norm_num : ENNReal.ofReal 4 = 4), ← ENNReal.ofReal_div_of_pos (by norm_num),
      show (4 : ℝ) / (2 : ℝ) = 2 by norm_num,
      ENNReal.toReal_ofReal (by norm_num)] at hf'
    have hh : MemLp (fun z => ‖f z‖ ^ 2) 2 μ := by
      simpa only [Real.rpow_two, show ENNReal.ofReal 2 = 2 by norm_num] using hf'
    exact (hρ''.mul hh : MemLp (fun z => ρ z ^ (5 / 2 : ℝ) * ‖f z‖ ^ 2) 1 μ).integrable le_rfl
  have hv' : MemLp v 4 μ := by
    have h := hv.mem.add (memLp_const (μ := μ) (p := 4) u)
    change MemLp (fun z => v z - u + u) ((4 : ℝ≥0) : ℝ≥0∞) μ at h
    simpa only [sub_add_cancel, ENNReal.coe_ofNat] using h
  refine ⟨integrable_mul hv', ?_⟩
  have hI₁ := integrable_mul (memLp_const (μ := μ) (p := 4) u)
  have hI₂ := integrable_mul hv.mem
  have hsplit : (∫ z, ρ z ^ (5 / 2 : ℝ) * ‖v z‖ ^ 2 ∂μ) ≤
      2 * (∫ z, ρ z ^ (5 / 2 : ℝ) * ‖u‖ ^ 2 ∂μ) +
        2 * (∫ z, ρ z ^ (5 / 2 : ℝ) * ‖v z - u‖ ^ 2 ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI₁.const_mul 2) (hI₂.const_mul 2)]
    refine integral_mono (integrable_mul hv') ((hI₁.const_mul 2).add (hI₂.const_mul 2))
      (fun z => ?_)
    have hvz : ‖v z‖ ≤ ‖u‖ + ‖v z - u‖ := by
      rw [add_comm]
      simpa only [sub_add_cancel] using norm_add_le (v z - u) u
    have hb : ‖v z‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v z - u‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hvz 2).trans (by nlinarith [sq_nonneg (‖u‖ - ‖v z-u‖)])
    have hh := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (hρ z) (5 / 2))
    linarith only [hh, show ρ z ^ (5 / 2 : ℝ) * (2 * ‖u‖ ^ 2 + 2 * ‖v z - u‖ ^ 2) =
      2 * (ρ z ^ (5 / 2 : ℝ) * ‖u‖ ^ 2) + 2 * (ρ z ^ (5 / 2 : ℝ) * ‖v z - u‖ ^ 2) by ring]
  have h1 := integral_rpow_mul_sq hρ hm.mem (memLp_const (μ := μ) (p := 4) u)
  have h2 := integral_rpow_mul_sq hρ hm.mem hv.mem
  rw [lp_const (by norm_num)] at h1
  have hR := Real.rpow_le_rpow (lp_nonneg _ _) hm.bound (by norm_num : 0 ≤ (5 / 2 : ℝ))
  have hW := pow_le_pow_left₀ (lp_nonneg _ _) hv.bound 2
  have h₁ := h1.trans (mul_le_mul_of_nonneg_right hR (sq_nonneg ‖u‖))
  have h₂ := h2.trans (mul_le_mul hR hW (sq_nonneg _) (Real.rpow_nonneg hm.nonneg _))
  linarith only [hsplit, h₁, h₂,
    show 2 * R ^ (5 / 2 : ℝ) * ‖u‖ ^ 2 = 2 * (R ^ (5 / 2 : ℝ) * ‖u‖ ^ 2) by ring,
    show 2 * R ^ (5 / 2 : ℝ) * W ^ 2 = 2 * (R ^ (5 / 2 : ℝ) * W ^ 2) by ring]

end SigmaModel.GradVelocityPositiveForms
