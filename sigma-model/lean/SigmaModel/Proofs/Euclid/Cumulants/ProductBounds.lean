module

public import SigmaModel.Defs.Euclid.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Sharp finite-product Hölder and telescoping estimates, P2:L2670–2677. -/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.EuclidCumulants

/-- Hölder for a finite product, retaining all of its individual norm bounds. -/
theorem product_eLpNorm {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset J) (f : J → Ω → ℝ) (p : ℝ≥0∞)
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    eLpNorm (fun x => ∏ i ∈ s, f i x) ((s.card • p⁻¹)⁻¹) μ ≤
      ∏ i ∈ s, eLpNorm (f i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty, zero_nsmul, ENNReal.inv_zero, prod_empty]
    rw [eLpNorm_exponent_top, eLpNormEssSup_const _ (IsProbabilityMeasure.ne_zero μ)]
    · simp
    · exact aestronglyMeasurable_const
  | insert i s hi ih =>
    have hprod := MemLp.fun_prod (p := fun _ => p) (fun j hj => hf j (mem_insert_of_mem hj))
    simp only [sum_const] at hprod
    simp only [prod_insert hi, card_insert_of_notMem hi, add_nsmul, one_nsmul]
    have hh : ENNReal.HolderTriple p (s.card • p⁻¹)⁻¹
        ((s.card • p⁻¹ + p⁻¹)⁻¹) := ⟨by simp [add_comm]⟩
    let _ := hh
    have h := eLpNorm_smul_le_mul_eLpNorm
      (hf i (mem_insert_self _ _)).aestronglyMeasurable hprod.aestronglyMeasurable
      (p := p) (q := (s.card • p⁻¹)⁻¹) (r := (s.card • p⁻¹ + p⁻¹)⁻¹)
    change eLpNorm (fun x => f i x * ∏ j ∈ s, f j x) _ μ ≤ _ at h
    exact h.trans (mul_le_mul_right (ih (fun j hj => hf j (mem_insert_of_mem hj))) _)

/-- Integrability and a sharp bound for the integral of a product. -/
theorem integral_product_bound {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset J) (f : J → Ω → ℝ) (p : ℝ≥0)
    (hp : (s.card : ℝ≥0) ≤ p) (hf : ∀ i ∈ s, MemLp (f i) (p : ℝ≥0∞) μ) :
    Integrable (fun x => ∏ i ∈ s, f i x) μ ∧
      |∫ x, ∏ i ∈ s, f i x ∂μ| ≤ ∏ i ∈ s, euclidLp μ p (f i) := by
  have hq : (1 : ℝ≥0∞) ≤ (s.card • (p : ℝ≥0∞)⁻¹)⁻¹ := by
    calc
      (1 : ℝ≥0∞) = 1⁻¹ := by simp
      _ ≤ (s.card • (p : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr ?_
    rw [nsmul_eq_mul]
    calc
      _ ≤ (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast hp
      _ ≤ 1 := ENNReal.mul_inv_le_one _
  have hm := MemLp.fun_prod (p := fun _ => (p : ℝ≥0∞)) hf
  simp only [sum_const] at hm
  have hi := hm.mono_exponent hq
  refine ⟨memLp_one_iff_integrable.mp hi, ?_⟩
  have hb := (eLpNorm_le_eLpNorm_of_exponent_le hq).trans
    (product_eLpNorm s f p hf)
  calc
    _ ≤ (eLpNorm (fun x => ∏ i ∈ s, f i x) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm]
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun x => ∏ i ∈ s, f i x))
      all_goals exact hm.aestronglyMeasurable
    _ ≤ (∏ i ∈ s, eLpNorm (f i) (p : ℝ≥0∞) μ).toReal :=
      ENNReal.toReal_mono (by exact ENNReal.prod_ne_top fun i hi => (hf i hi).eLpNorm_ne_top) hb
    _ = _ := by simp [euclidLp, ENNReal.toReal_prod]

end SigmaModel.EuclidCumulants
