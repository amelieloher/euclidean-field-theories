module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integrated drift in the variance increment

The contribution of the drift of (2.2) over a short interval has a second moment of
order the square of the interval length. This gives its estimate after normalization
in the proof of (2.5).
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.HelfferSjostrand.Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem integral_norm_sq_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → E} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun x => ‖f x‖)
    (g := fun _ => (1 : ℝ)) hconj
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => zero_le_one)
    (by rw [he]; exact hf.norm) (memLp_const 1)
  simp only [mul_one, Real.rpow_two, integral_const, smul_eq_mul, one_pow] at hs
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hs
  have hnorm := (norm_integral_le_integral_norm f).trans hs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt measureReal_nonneg, mul_comm] at hsq
  exact hsq

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A finite squared-norm integral gives the second moment in the supremum norm used in (2.5). -/
public theorem memLp_two_of_lintegral_enorm_sq {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {f : A → E} (hf : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hf).2 ⟨hf.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_def]
  convert hfin using 2
  funext x
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f x‖),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [CompleteSpace E] in
/-- A uniform second moment for the drift gives a quadratic bound on its time integral. -/
public theorem lintegral_integrated_drift_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {D : ℝ × Ω → E} (hD : Measurable D) {r u : ℝ} (hru : r ≤ u) {C : ℝ≥0∞}
    (hC : C < ⊤)
    (hbound : ∀ q ∈ Icc r u, ∫⁻ ω, ‖D (q, ω)‖ₑ ^ 2 ∂P ≤ C) :
    (∫⁻ ω, ‖∫ q in r..u, D (q, ω)‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (u - r) ^ 2 * C := by
  let μ : Measure ℝ := volume.restrict (Ioc r u)
  have hc : μ univ = ENNReal.ofReal (u - r) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  have hm : Measurable (fun z : ℝ × Ω => ‖D z‖ₑ ^ 2) := hD.enorm.pow_const _
  have hb : ∫⁻ z, ‖D z‖ₑ ^ 2 ∂(μ.prod P) ≤ μ univ * C := by
    rw [lintegral_prod _ hm.aemeasurable, mul_comm, ← lintegral_const]
    apply lintegral_mono_ae
    exact (ae_restrict_mem measurableSet_Ioc).mono fun q hq =>
      hbound q ⟨hq.1.le, hq.2⟩
  have hfin : ∫⁻ z, ‖D z‖ₑ ^ 2 ∂(μ.prod P) < ⊤ :=
    hb.trans_lt (ENNReal.mul_lt_top (by rw [hc]; exact ENNReal.ofReal_lt_top) hC)
  have hω : ∀ᵐ ω ∂P, ∫⁻ q, ‖D (q, ω)‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [lintegral_prod_symm _ hm.aemeasurable] at hfin
    exact ae_lt_top (hm.lintegral_prod_left') hfin.ne
  calc
    _ ≤ ∫⁻ ω, μ univ * ∫⁻ q, ‖D (q, ω)‖ₑ ^ 2 ∂μ ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hω] with ω hw
      have hma : Measurable (fun q => D (q, ω)) :=
        hD.comp (measurable_id.prodMk measurable_const)
      have hint : Integrable (fun q => ‖D (q, ω)‖ ^ 2) μ := by
        refine ⟨(hma.norm.pow_const _).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def]
        convert hw using 2
        funext q
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖D (q, ω)‖),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hLp := (memLp_two_iff_integrable_sq_norm hma.aestronglyMeasurable).2 hint
      have h := integral_norm_sq_le hLp
      rw [intervalIntegral.integral_of_le hru]
      have hreal : ENNReal.ofReal (μ.real univ) = μ univ :=
        ENNReal.ofReal_toReal (measure_ne_top μ _)
      calc
        ‖∫ q, D (q, ω) ∂μ‖ₑ ^ 2 = ENNReal.ofReal (‖∫ q, D (q, ω) ∂μ‖ ^ 2) := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        _ ≤ ENNReal.ofReal (μ.real univ * ∫ q, ‖D (q, ω)‖ ^ 2 ∂μ) :=
          ENNReal.ofReal_le_ofReal h
        _ = _ := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, hreal,
            ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
          simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = μ univ * (∫⁻ z, ‖D z‖ₑ ^ 2 ∂(μ.prod P)) := by
      rw [lintegral_const_mul _ hm.lintegral_prod_left', lintegral_prod_symm _ hm.aemeasurable]
    _ ≤ _ := by
      rw [hc, pow_two, mul_assoc]
      gcongr
      simpa only [hc] using hb

end KPZ.HelfferSjostrand.Energy
