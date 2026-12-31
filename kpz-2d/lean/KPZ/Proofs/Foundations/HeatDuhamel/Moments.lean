module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.HeatDuhamel.Bochner
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Averaging uniform probability moments against the exponential weight in the past. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KPZ.Foundations.HeatDuhamel

theorem weighted_past_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ × Ω → ℝ} (hf : Measurable f)
    {p K c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hK₀ : 0 ≤ K)
    (hK : ∀ s, eLpNorm (fun ω => f (s,ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal K)
    (t : ℝ) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s => Real.exp (-c * (t-s)) * f (s,ω)) (Iio t)) ∧
      eLpNorm (fun ω => ∫ s in Iio t, Real.exp (-c * (t-s)) * f (s,ω))
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal (K/c) := by
  let μ := (volume : Measure ℝ).restrict (Iio t)
  let w (s : ℝ) := c * Real.exp (-c * (t-s))
  have hw₀ (s : ℝ) : 0 ≤ w s := by positivity
  have hw : Measurable w := by unfold w; fun_prop
  have hwe (s : ℝ) : w s = (c * Real.exp (-c*t)) * Real.exp (c*s) := by
    unfold w
    rw [show -c * (t-s) = -c*t + c*s by ring, Real.exp_add, mul_assoc]
  have hwi : Integrable w μ := by
    rw [show w = _ from funext hwe]
    exact ((integrableOn_exp_mul_Iic hc t).mono_set Iio_subset_Iic_self).const_mul _
  have hwI : (∫ s, w s ∂μ) = 1 := by
    simp_rw [hwe]
    rw [integral_const_mul, show (∫ s, Real.exp (c*s) ∂μ) =
      ∫ s in Iic t, Real.exp (c*s) from integral_Iic_eq_integral_Iio.symm,
      integral_exp_mul_Iic hc, neg_mul, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  let d (s : ℝ) := Real.toNNReal (w s)
  have hd : Measurable d := hw.real_toNNReal
  let ν := μ.withDensity fun s => (d s : ℝ≥0∞)
  let : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ s, ENNReal.ofReal (w s) ∂μ) = 1
    exact (ofReal_integral_eq_lintegral_ofReal hwi (Filter.Eventually.of_forall hw₀)).symm.trans
      (by rw [hwI, ENNReal.ofReal_one])⟩
  obtain ⟨hi, h⟩ := averaged_moment (ν := ν) hf (by simpa using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top hK₀ hK
  have hI := hi.mono fun ω hω => (integrable_withDensity_iff_integrable_smul hd).mp hω
  have he (ω : Ω) : (∫ s, f (s,ω) ∂ν) =
      c * ∫ s in Iio t, Real.exp (-c*(t-s)) * f (s,ω) := by
    rw [integral_withDensity_eq_integral_smul hd]
    simp only [NNReal.smul_def, smul_eq_mul, d, Real.coe_toNNReal _ (hw₀ _), w, mul_assoc]
    exact integral_const_mul _ _
  refine ⟨hI.mono fun ω hω => ?_, ?_⟩
  · have hh := hω.const_mul c⁻¹
    have heq : (fun s => c⁻¹ * d s • f (s,ω)) =
        fun s => Real.exp (-c * (t-s)) * f (s,ω) := by
      funext s
      simp only [NNReal.smul_def, smul_eq_mul, d, Real.coe_toNNReal _ (hw₀ _), w, mul_assoc,
        ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc.ne', one_mul]
    exact heq ▸ hh
  · have hEq : (fun ω => ∫ s in Iio t, Real.exp (-c * (t-s)) * f (s,ω)) =
        c⁻¹ • (fun ω => ∫ s, f (s,ω) ∂ν) := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, he, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    rw [hEq, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), div_eq_mul_inv, mul_comm]

end KPZ.Foundations.HeatDuhamel
