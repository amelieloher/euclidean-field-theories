module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.Cubic.FormIntegration
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! A uniformly bounded conditional score variance controls the
square norm of the differentiated prediction. -/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.S12Step

open TwoGrad

theorem memLp_conditional_score_pairing {ι : Type} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure (ι → ℝ)} {ν : Measure Y} {K : Y → Measure (ι → ℝ)}
    (hK : Measurable K) (hm : ν.bind K = μ)
    {F : (ι → ℝ) → ℂ} (hF : MemLp F 2 μ) {S : Y → (ι → ℝ) → ℝ} {D : Y → ℂ}
    (hD : AEStronglyMeasurable D ν) {B : ℝ}
    (hscore : ∀ᵐ y ∂ν, MemLp (fun x => (S y x : ℂ)) 2 (K y) ∧
        Real.sqrt (sqNorm (K y) (fun x => (S y x : ℂ))).toReal ≤ B ∧
        D y = ∫ x, S y x • F x ∂K y) :
    MemLp D 2 ν := by
  let f (x : ι → ℝ) := ‖F x‖ₑ ^ 2
  have hmf : AEMeasurable f (ν.bind K) :=
    hm.symm ▸ hF.aestronglyMeasurable.aemeasurable.enorm.pow_const _
  let U (y : Y) := ∫⁻ x, f x ∂K y
  have hU : AEMeasurable U ν :=
    (Measure.aemeasurable_lintegral hmf).comp_aemeasurable hK.aemeasurable
  have hUint : (∫⁻ y, U y ∂ν) = sqNorm μ F :=
    (Measure.lintegral_bind hK.aemeasurable hmf).symm.trans (congrArg (fun m => ∫⁻ x, f x ∂m) hm)
  have hFpost : ∀ᵐ y ∂ν, MemLp F 2 (K y) := by
    have hh : MemLp F 2 (ν.bind K) := hm.symm ▸ hF
    filter_upwards [hK.aemeasurable.ae_of_bind hh.aestronglyMeasurable.aemeasurable,
      ae_lt_top' hU (hUint ▸ scalar_sqNorm_ne_top hF)] with y hy hfin
    change eLpNorm F 2 (K y) < ∞
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hy.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have hp : ∀ᵐ y ∂ν, ‖D y‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) * U y := by
    filter_upwards [hscore, hFpost] with y hs hfy
    have hh : D y = l2Inner (K y) (fun x => (S y x : ℂ)) F := by
      simpa only [l2Inner, Complex.conj_ofReal, Complex.real_smul] using hs.2.2
    have hbound := (cubic_l2Inner_bound hs.1 hfy).trans
      (mul_le_mul_of_nonneg_right hs.2.1 (Real.sqrt_nonneg _))
    rw [← hh] at hbound
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
    have he := ENNReal.ofReal_le_ofReal hsq
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (scalar_sqNorm_ne_top hfy)] at he
    exact he
  change eLpNorm D 2 ν < ∞
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hD]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  have hh := lintegral_mono_ae hp
  rw [lintegral_const_mul'' _ hU, hUint] at hh
  exact (hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (scalar_sqNorm_ne_top hF)))).ne

end Phi44.Proofs.S12Step
