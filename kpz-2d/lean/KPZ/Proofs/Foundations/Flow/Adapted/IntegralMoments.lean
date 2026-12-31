module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Uniform moment bounds for integrals over a finite path law

On a probability space the norm of the integral is bounded by the section's
Lp norm. Tonelli and uniform bounds in the other variable then bound the moment
of the integral. The same Tonelli argument gives almost sure integrability.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Adapted

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {Λ : Measure A} [IsFiniteMeasure Λ] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : A × Ω → ℝ} {p : ℝ} {B : ℝ≥0∞}

private theorem moment_integral_le (hp : 0 < p) {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {g : A → ℝ} (hg : Measurable g)
    (h : eLpNorm g (ENNReal.ofReal p) μ ≤ B) :
    (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤ B ^ p := by
  rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    one_div, ENNReal.rpow_inv_le_iff hp] at h

public theorem integrable_prod_of_uniform (hp : 1 ≤ p) (hB : B < ∞) (hf : Measurable f)
    (h : ∀ x, eLpNorm (fun ω => f (x, ω)) (ENNReal.ofReal p) P ≤ B) :
    Integrable f (Λ.prod P) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hnorm : (∫⁻ q, ‖f q‖ₑ ^ p ∂Λ.prod P) ≤ B ^ p * Λ univ := by
    rw [lintegral_prod _ (hf.enorm.pow_const p).aemeasurable, ← lintegral_const]
    apply lintegral_mono
    intro x
    exact moment_integral_le hp' (hf.comp (measurable_const.prodMk measurable_id)) (h x)
  have hmem : MemLp f (ENNReal.ofReal p) (Λ.prod P) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.mpr hp').ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp'.le]
    exact hnorm.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp'.le hB.ne)
      (measure_lt_top Λ univ))
  exact hmem.integrable (by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)

private theorem norm_integral_le_section {μ : Measure A} [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    {g : A → ℝ} (hg : Measurable g) :
    ‖∫ x, g x ∂μ‖ₑ ^ p ≤ ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  have hp' := zero_lt_one.trans_le hp
  have hpp : 1 ≤ ENNReal.ofReal p := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  apply (ENNReal.le_rpow_inv_iff hp').mp
  rw [← one_div, ← ENNReal.toReal_ofReal hp'.le,
    ← eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp').ne'
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
  exact eLpNorm_le_eLpNorm_of_exponent_le hpp

omit [IsFiniteMeasure Λ] in
private theorem eLpNorm_integral_le_probability [IsProbabilityMeasure Λ] (hp : 1 ≤ p)
    (hf : Measurable f)
    (h : ∀ x, eLpNorm (fun ω => f (x, ω)) (ENNReal.ofReal p) P ≤ B) :
    eLpNorm (fun ω => ∫ x, f (x, ω) ∂Λ) (ENNReal.ofReal p) P ≤ B := by
  have hp' := zero_lt_one.trans_le hp
  have hm := hf.stronglyMeasurable.integral_prod_left' (μ := Λ)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp').ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp'.le,
    one_div, ENNReal.rpow_inv_le_iff hp']
  calc
    _ ≤ ∫⁻ ω, ∫⁻ x, ‖f (x, ω)‖ₑ ^ p ∂Λ ∂P := by
      apply lintegral_mono
      intro ω
      exact norm_integral_le_section hp (hf.comp (measurable_id.prodMk measurable_const))
    _ = ∫⁻ x, ∫⁻ ω, ‖f (x, ω)‖ₑ ^ p ∂P ∂Λ := by
      rw [← lintegral_prod_symm' _ (hf.enorm.pow_const p), lintegral_prod _ (hf.enorm.pow_const p).aemeasurable]
    _ ≤ B ^ p := by
      calc
        _ ≤ ∫⁻ _ : A, B ^ p ∂Λ := lintegral_mono fun x =>
          moment_integral_le hp' (hf.comp (measurable_const.prodMk measurable_id)) (h x)
        _ = B ^ p := by rw [lintegral_const, measure_univ, mul_one]

public theorem eLpNorm_integral_le_uniform (hp : 1 ≤ p) (hf : Measurable f)
    (h : ∀ x, eLpNorm (fun ω => f (x, ω)) (ENNReal.ofReal p) P ≤ B) :
    eLpNorm (fun ω => ∫ x, f (x, ω) ∂Λ) (ENNReal.ofReal p) P ≤ B * Λ univ := by
  by_cases h0 : Λ univ = 0
  · have hΛ : Λ = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [hΛ]
  let μ : Measure A := (Λ univ)⁻¹ • Λ
  have htop : Λ univ ≠ ∞ := (measure_lt_top Λ univ).ne
  let : IsProbabilityMeasure μ := ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]⟩
  have he : Λ univ • μ = Λ := by
    change Λ univ • ((Λ univ)⁻¹ • Λ) = Λ
    rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
  have hi : (fun ω => ∫ x, f (x, ω) ∂Λ) =
      Λ.real univ • (fun ω => ∫ x, f (x, ω) ∂μ) := by
    funext ω
    change (∫ x, f (x, ω) ∂Λ) = (Λ univ).toReal • (∫ x, f (x, ω) ∂μ)
    nth_rw 1 [← he]
    exact integral_smul_measure _ _
  rw [hi, eLpNorm_const_smul, measureReal_def, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal htop, mul_comm B]
  gcongr
  exact eLpNorm_integral_le_probability hp hf h

end KPZ.Foundations.Adapted
