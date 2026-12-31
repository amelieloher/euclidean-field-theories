module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time averages in the tangent equation

The mean square of the average of a drift over a short time interval is controlled
by the mean square of the drift on that interval. This is used to take the initial
tangent derivative in (2.4).
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Equation

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_sq_le (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, f q ∂μ) ^ 2 ≤ μ univ * ∫⁻ q, f q ^ 2 ∂μ := by
  have hc : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (f := fun _ => 1) (g := f) measurable_const.aemeasurable hf.aemeasurable
  simp only [Pi.mul_apply, one_mul,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [mul_pow]
  simp only [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

/-- If the mean square of a jointly measurable drift goes to zero at the initial time,
then the mean square of its time average goes to zero there. -/
public theorem timeAverage_tendsto_zero [SFinite P] {D : ℝ × Ω → E}
    (hD : Measurable D)
    (hlim : Tendsto (fun q => ∫⁻ ω, ‖D (q, ω)‖ₑ ^ 2 ∂P) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∫⁻ ω, ‖t⁻¹ • (∫ q in 0..t, D (q, ω))‖ₑ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨a, b, hab, hbound⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp (ENNReal.tendsto_nhds_zero.mp hlim ε hε))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hab.2)] with t ht ht'
  have htpos : 0 < t := ht
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let c := ENNReal.ofReal t
  have hμ : μ univ = c := by simp [μ, c, Real.volume_Ioc]
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr htpos).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm : ‖t⁻¹‖ₑ = c⁻¹ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le),
      ENNReal.ofReal_inv_of_pos htpos]
  let F (z : ℝ × Ω) := ‖D z‖ₑ ^ 2
  have hF : Measurable F := hD.enorm.pow_const _
  have hflip : Measurable (fun z : Ω × ℝ => F z.swap) := hF.comp measurable_swap
  calc
    (∫⁻ ω, ‖t⁻¹ • (∫ q in 0..t, D (q, ω))‖ₑ ^ 2 ∂P) ≤
        ∫⁻ ω, c⁻¹ * ∫⁻ q, F (q, ω) ∂μ ∂P := by
      apply lintegral_mono
      intro ω
      change ‖t⁻¹ • (∫ q in 0..t, D (q, ω))‖ₑ ^ 2 ≤ c⁻¹ * ∫⁻ q, F (q, ω) ∂μ
      rw [intervalIntegral.integral_of_le htpos.le, enorm_smul, hnorm, mul_pow]
      have h := lintegral_sq_le μ (fun q => ‖D (q, ω)‖ₑ)
        (hD.enorm.comp (measurable_id.prodMk measurable_const))
      calc
        c⁻¹ ^ 2 * ‖∫ q, D (q, ω) ∂μ‖ₑ ^ 2 ≤ c⁻¹ ^ 2 * (c * ∫⁻ q, F (q, ω) ∂μ) :=
          by
            gcongr
            exact (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans
              (by rwa [hμ] at h)
        _ = c⁻¹ * ∫⁻ q, F (q, ω) ∂μ := by
          rw [pow_two, mul_assoc, ← mul_assoc c⁻¹ c, ENNReal.inv_mul_cancel hc0 hctop,
            one_mul]
    _ = c⁻¹ * ∫⁻ q, ∫⁻ ω, F (q, ω) ∂P ∂μ := by
      have hm : Measurable (fun ω => ∫⁻ q, F (q, ω) ∂μ) := hflip.lintegral_prod_right'
      have hs := lintegral_prod (μ := P) (ν := μ) _ hflip.aemeasurable
      rw [lintegral_prod_swap, lintegral_prod _ hF.aemeasurable] at hs
      rw [lintegral_const_mul _ hm]
      exact congrArg (c⁻¹ * ·) hs.symm
    _ ≤ c⁻¹ * (ε * c) := by
      gcongr
      rw [← hμ, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with q hq
      exact hbound ⟨hab.1.trans hq.1, hq.2.trans_lt ht'⟩ hq.1
    _ = ε := by
      rw [mul_comm ε c, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

omit [NormedSpace ℝ E] in
/-- A first moment bounded uniformly for `t ∈ [0, T]` gives, almost surely, integrability of `q ↦
D (q, ω)` on `[0, T]`. -/
public theorem ae_integrableOn_time [SFinite P] [SecondCountableTopology E]
    {D : ℝ × Ω → E} (hD : Measurable D) {T : ℝ} {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hb : ∀ t ∈ Icc 0 T, ∫⁻ ω, ‖D (t, ω)‖ₑ ∂P ≤ M) :
    ∀ᵐ ω ∂P, IntegrableOn (fun q => D (q, ω)) (Icc 0 T) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hi : Integrable D (μ.prod P) := by
    refine ⟨hD.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hD.enorm.aemeasurable]
    apply lt_of_le_of_lt (b := ∫⁻ _ : ℝ, M ∂μ)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
        with q hq
      exact hb q hq
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top hM.lt_top (measure_lt_top _ _)
  exact hi.prod_left_ae

omit [MeasurableSpace E] [BorelSpace E] in
/-- A positive-time integrated identity extends to zero by the initial trace
and integrability of the drift. -/
public theorem initial_increment [CompleteSpace E] {D U : ℝ → E} {t : ℝ}
    (ht : 0 < t) (hD : IntegrableOn D (Icc 0 t))
    (hU : Tendsto U (𝓝[>] 0) (𝓝 (U 0)))
    (he : ∀ s ∈ Ioc 0 t, U t - U s = ∫ q in s..t, D q) :
    U t - U 0 = ∫ q in 0..t, D q := by
  have hn : (𝓝[>] (0 : ℝ)) = 𝓝[Ioc 0 t] 0 := by
    rw [← Ioi_inter_Iic, inter_comm]
    exact (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iic_mem_nhds ht))).symm
  have hDu : IntegrableOn D (uIcc 0 t) := by simpa only [uIcc_of_le ht.le] using hD
  have hi := intervalIntegral.continuousOn_primitive_interval_left hDu
  have htend : Tendsto (fun s => ∫ q in s..t, D q) (𝓝[>] 0)
      (𝓝 (∫ q in 0..t, D q)) := by
    rw [hn]
    rw [uIcc_of_le ht.le] at hi
    exact (hi 0 ⟨le_rfl, ht.le⟩).mono Ioc_subset_Icc_self
  apply tendsto_nhds_unique (tendsto_const_nhds.sub hU)
  exact htend.congr' (by
    rw [hn]
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (he s hs).symm)

end KPZ.HelfferSjostrand.Equation
