module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite moments of time integrals

A finite-measure integral bound and its exponential-kernel specialization,
used for EuclidParamUniformMoments (P2:L2629, P2:L2635).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace SigmaModel.ParamMoments

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {η : Measure S} [IsFiniteMeasure η]

/-- A uniform slice Lp bound controls the norm of a function dominated by the
integral of the slice norms. The upper bound uses only the total time measure. -/
theorem eLpNorm_le_of_lintegral {g : Ω → ℝ} {F : Ω × S → ℝ} {p : ℝ≥0}
    (hp : 1 ≤ p) (hg : AEStronglyMeasurable g μ) (hF : Measurable F)
    {C K : ℝ≥0∞} (hK : 1 ≤ K) (hη : η univ ≤ K)
    (hb : ∀ᵐ s ∂η, eLpNorm (fun ω => F (ω,s)) p μ ≤ C)
    (hdom : ∀ᵐ ω ∂μ, ‖g ω‖ₑ ≤ ∫⁻ s, ‖F (ω,s)‖ₑ ∂η) :
    eLpNorm g p μ ≤ (K ^ (p : ℝ) * (C ^ (p : ℝ) * K)) ^ (1 / (p : ℝ)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < (p : ℝ) := by exact_mod_cast zero_lt_iff.mpr hp0
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpow (ω : Ω) : (∫⁻ s, ‖F (ω,s)‖ₑ ∂η) ^ (p : ℝ) ≤
      K ^ (p : ℝ) * ∫⁻ s, ‖F (ω,s)‖ₑ ^ (p : ℝ) ∂η := by
    have hm : AEStronglyMeasurable (fun s => F (ω,s)) η :=
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hr : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr (div_le_one hpr |>.mpr hp1)
    have hmass : η univ ^ (1 - 1 / (p : ℝ)) ≤ K :=
      (ENNReal.rpow_le_rpow hη hr).trans (by
        calc
          _ ≤ K ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hK
            (sub_le_self _ (one_div_nonneg.mpr hpr.le))
          _ = K := ENNReal.rpow_one _)
    have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := η)
      (p := 1) (q := (p : ℝ≥0∞)) (by exact_mod_cast hp) hm
    rw [eLpNorm_one_eq_lintegral_enorm hm, ENNReal.toReal_one, one_div_one,
      ENNReal.coe_toReal] at hnorm
    have h := ENNReal.rpow_le_rpow (hnorm.trans (mul_le_mul' le_rfl hmass)) hpr.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpr.le, eLpNorm_nnreal_pow_eq_lintegral hp0 hm,
      mul_comm] at h
    exact h
  have h1 : (∫⁻ ω, ‖g ω‖ₑ ^ (p : ℝ) ∂μ) ≤
      K ^ (p : ℝ) * (C ^ (p : ℝ) * K) := calc
    _ ≤ ∫⁻ ω, K ^ (p : ℝ) * (∫⁻ s, ‖F (ω,s)‖ₑ ^ (p : ℝ) ∂η) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hdom] with ω hω
      exact (ENNReal.rpow_le_rpow hω hpr.le).trans (hpow ω)
    _ = K ^ (p : ℝ) * (∫⁻ s, ∫⁻ ω, ‖F (ω,s)‖ₑ ^ (p : ℝ) ∂μ ∂η) := by
      rw [lintegral_const_mul _ (hF.enorm.pow_const _).lintegral_prod_right]
      rw [lintegral_lintegral_swap (hF.enorm.pow_const _).aemeasurable]
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ ∫⁻ s, C ^ (p : ℝ) ∂η := by
          apply lintegral_mono_ae
          filter_upwards [hb] with s hs
          have hm : AEStronglyMeasurable (fun ω => F (ω,s)) μ :=
            (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          rw [← eLpNorm_nnreal_pow_eq_lintegral hp0 hm]
          exact ENNReal.rpow_le_rpow hs hpr.le
        _ = C ^ (p : ℝ) * η univ := lintegral_const _
        _ ≤ _ := mul_le_mul' le_rfl hη
  rw [eLpNorm_nnreal_eq_lintegral hp0 hg]
  exact ENNReal.rpow_le_rpow h1 (by positivity)

/-- Exponential time kernel on the one-sided interval. -/
@[expose] noncomputable def timeMeasure (γ t : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 t)).withDensity (fun s => ENNReal.ofReal (Real.exp (-γ * (t-s))))

theorem timeMeasure_mass {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    timeMeasure γ t univ ≤ ENNReal.ofReal γ⁻¹ := by
  let f : ℝ → ℝ := fun s => Real.exp (-γ * (t-s))
  have hf : Continuous f := by fun_prop
  have hi : Integrable f (volume.restrict (Ioc 0 t)) := by
    exact (hf.intervalIntegrable (μ := volume) 0 t).1
  have heq : ∫ s in 0..t, f s = γ⁻¹ * (1 - Real.exp (-γ * t)) := by
    have hd (s : ℝ) : HasDerivAt (fun u => γ⁻¹ * Real.exp (-γ * (t-u))) (f s) s := by
      have hd := (((hasDerivAt_id s).const_sub t).const_mul (-γ)).exp.const_mul γ⁻¹
      convert hd using 1
      · rfl
      · dsimp [f]
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hf.intervalIntegrable 0 t)]
    simp
    ring
  unfold timeMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => (Real.exp_pos _).le)]
  change ENNReal.ofReal (∫ s in Ioc 0 t, f s) ≤ _
  rw [← intervalIntegral.integral_of_le ht, heq]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (inv_nonneg.mpr hγ.le) (sub_le_self _ (Real.exp_pos _).le))

end SigmaModel.ParamMoments

