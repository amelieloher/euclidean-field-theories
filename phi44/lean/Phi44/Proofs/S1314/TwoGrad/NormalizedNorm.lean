module

public import Phi44.Defs.S12.WeakCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Norm bound after normalizing the two responses

The gradient of the difference of the normalized responses in line
5232 is controlled by the gradient difference and the smaller
response coefficient.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem normalized_sub_norm_sq {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a)
    (u v : ℂ) :
    ‖u / (a : ℂ) - v / (b : ℂ)‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * (a - b) ^ 2 * ‖v‖ ^ 2 := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have h1 : ‖(a : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le, inv_le_one₀ ha₀]
    exact ha
  have h2 : ‖(a : ℂ)⁻¹ - (b : ℂ)⁻¹‖ ≤ a - b := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hb₀ hba)), neg_sub]
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hb₀.ne' ha₀.ne']
    simp only [one_mul, mul_one]
    have hden : 1 ≤ b * a := one_le_mul_of_one_le_of_one_le hb ha
    exact div_le_self (sub_nonneg.mpr hba) hden
  rw [show u / (a : ℂ) - v / (b : ℂ) =
    (a : ℂ)⁻¹ * (u - v) + ((a : ℂ)⁻¹ - (b : ℂ)⁻¹) * v by
      simp only [div_eq_mul_inv]; ring]
  have ht := add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg (u - v)))
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  have h : ‖(a : ℂ)⁻¹ * (u - v) + ((a : ℂ)⁻¹ - (b : ℂ)⁻¹) * v‖ ≤
      ‖u - v‖ + (a - b) * ‖v‖ :=
    (norm_add_le _ _).trans (by simpa only [norm_mul, one_mul] using ht)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith only [sq_nonneg (‖u - v‖ - (a - b) * ‖v‖)])

private theorem sqNormField_aemeasurable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (ι → ℝ)} {v : (ι → ℝ) → κ → ℂ}
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    AEMeasurable (fun x => ∑ i, ‖v x i‖ₑ ^ 2) μ := by
  have h (i : κ) : AEMeasurable (fun x => ‖v x i‖ₑ ^ 2) μ :=
    ((hv i).aestronglyMeasurable.aemeasurable.enorm).pow_const _
  fun_prop

/-- An integrated version of the normalization estimate in line 5232. -/
public theorem sqNormField_normalized_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (ι → ℝ)} (u v : (ι → ℝ) → κ → ℂ)
    (hu : ∀ i, MemLp (fun x => u x i) 2 μ) (hv : ∀ i, MemLp (fun x => v x i) 2 μ)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) :
    sqNormField μ (fun x i => u x i / (a : ℂ) - v x i / (b : ℂ)) ≤
      2 * sqNormField μ (fun x i => u x i - v x i) +
        ENNReal.ofReal (2 * (a - b) ^ 2) * sqNormField μ v := by
  unfold sqNormField
  let f (x : ι → ℝ) := ∑ i, ‖u x i - v x i‖ₑ ^ 2
  let g (x : ι → ℝ) := ∑ i, ‖v x i‖ₑ ^ 2
  have hf : AEMeasurable f μ :=
    sqNormField_aemeasurable (v := fun x i => u x i - v x i) (fun i => (hu i).sub (hv i))
  have hg : AEMeasurable g μ := sqNormField_aemeasurable hv
  change _ ≤ 2 * (∫⁻ x, f x ∂μ) + ENNReal.ofReal (2 * (a - b) ^ 2) * (∫⁻ x, g x ∂μ)
  rw [← lintegral_const_mul'' _ hf, ← lintegral_const_mul'' _ hg, ← lintegral_add_left' (hf.const_mul _)]
  apply lintegral_mono
  intro x
  simp only [f, g, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hn := ENNReal.ofReal_le_ofReal (normalized_sub_norm_sq ha hb hba (u x i) (v x i))
  rwa [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at hn

end Phi44.Proofs.TwoGrad
