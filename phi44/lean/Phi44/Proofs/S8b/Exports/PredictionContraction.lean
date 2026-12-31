module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# L² contraction for the observation kernels

The contraction of a probability kernel's conditional expectation,
used for integrability in Proposition 8.22, paper line 2666.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs

/-- Jensen's squared bound under a probability or subprobability law. -/
public theorem exports_enorm_integral_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hmass : μ Set.univ ≤ 1) (F : X → ℂ) (hF : AEMeasurable F μ) :
    ‖∫ x, F x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh hF.enorm
    ((measurable_const : Measurable (fun _ : X => (1 : ℝ≥0∞))).aemeasurable)
  simp only [Pi.mul_def, mul_one, lintegral_const, ENNReal.rpow_ofNat, one_pow, one_mul] at he
  have hpow : (μ Set.univ) ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hmass (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hnorm := (enorm_integral_le_lintegral_enorm F).trans (he.trans (mul_le_of_le_one_right' hpow))
  calc
    _ ≤ ((∫⁻ x, ‖F x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left' hnorm 2
    _ = _ := by
      rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
      norm_num

public theorem exports_kernel_contraction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (κ : Y → Measure X) (hκ : Measurable κ) (hmass : ∀ y, κ y Set.univ ≤ 1)
    (F : X → ℂ) (hF : MemLp F 2 (ν.bind κ)) :
    MemLp (fun y => ∫ x, F x ∂κ y) 2 ν ∧
      (∫⁻ y, ‖∫ x, F x ∂κ y‖ₑ ^ 2 ∂ν) ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν.bind κ := by
  let K : Kernel Y X := ⟨κ, hκ⟩
  have hFs := hF.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun y => ∫ x, F x ∂κ y) ν := by
    refine ⟨(fun y => ∫ x, hFs.mk F x ∂K y), hFs.stronglyMeasurable_mk.integral_kernel, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_bind hκ.aemeasurable hFs.ae_eq_mk] with y hy
    exact integral_congr_ae hy
  have hfinite : (∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν.bind κ) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hF.eLpNorm_lt_top
  have hbind := Measure.lintegral_bind hκ.aemeasurable (hFs.aemeasurable.enorm.pow_const (2 : ℕ))
  have hinner : ∀ᵐ y ∂ν, MemLp F 2 (κ y) := by
    have H := ae_lt_top' (μ := ν)
      ((Measure.aemeasurable_lintegral (hFs.aemeasurable.enorm.pow_const (2 : ℕ))).comp_aemeasurable
        hκ.aemeasurable) (hbind ▸ hfinite).ne
    filter_upwards [hκ.aemeasurable.ae_of_bind hFs.aemeasurable, H] with y hy hfin
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hy.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have hsq : (∫⁻ y, ‖∫ x, F x ∂κ y‖ₑ ^ 2 ∂ν) ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν.bind κ := by
    rw [hbind]
    apply lintegral_mono_ae
    filter_upwards [hinner] with y hy
    exact exports_enorm_integral_sq_le (κ y) (hmass y) F hy.aestronglyMeasurable.aemeasurable
  refine ⟨?_, hsq⟩
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hsq.trans_lt hfinite).ne

end Phi44.Proofs
