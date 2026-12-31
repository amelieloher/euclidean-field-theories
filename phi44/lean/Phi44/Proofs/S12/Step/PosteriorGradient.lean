module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.Step.PosteriorSmooth
import Phi44.Proofs.S12.Step.ScoreNorm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.Cubic.LowRateTerms

/-! A square-integrable derivative of a one-step conditional expectation,
using the conditional variance of the score. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs.S12Step

private theorem covariance_center {ι : Type} {K : Measure (ι → ℝ)}
    [IsProbabilityMeasure K] {F : (ι → ℝ) → ℂ} {S : (ι → ℝ) → ℝ}
    (hF : MemLp F 2 K) (hS : MemLp S 2 K) (c : ℝ) :
    (∫ φ, (S φ - c) • F φ ∂K) - (∫ φ, S φ - c ∂K) • (∫ φ, F φ ∂K) =
      ∫ φ, (S φ - ∫ x, S x ∂K) • F φ ∂K := by
  let a := ∫ x, S x ∂K
  have hsI : Integrable S K := hS.integrable (by norm_num)
  have hsc : MemLp (fun φ => ((S φ - c : ℝ) : ℂ)) 2 K :=
    Complex.ofRealCLM.comp_memLp' (hS.sub (memLp_const c))
  have hmul : Integrable (fun φ => (S φ - c) • F φ) K := by
    refine (hsc.integrable_mul hF).congr (ae_of_all _ fun φ => ?_)
    change ((S φ - c : ℝ) : ℂ) * F φ = (S φ - c) • F φ
    rw [Complex.real_smul]
  have hfI : Integrable F K := hF.integrable (by norm_num)
  have hmean : (∫ φ, S φ - c ∂K) = a - c := by
    rw [integral_sub hsI (integrable_const _), integral_const, probReal_univ, one_smul]
  have hscal : (a - c) • (∫ φ, F φ ∂K) = ∫ φ, (a - c) • F φ ∂K :=
    (integral_smul (a - c) F).symm
  have hscalI : Integrable (fun φ => (a - c) • F φ) K := hfI.smul (a - c)
  rw [hmean, hscal, ← integral_sub hmul hscalI]
  apply integral_congr_ae
  filter_upwards with φ
  rw [← sub_smul]
  congr 1
  ring

theorem conditional_grad_memLp {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : HasGibbsDensity H)
    {ν : Measure (TorusField N)} (hK : Measurable (conditionalLaw b H))
    (hMarg : ν.bind (conditionalLaw b H) = gibbsLaw H)
    (hp : ∀ ψ, IsProbabilityMeasure (conditionalLaw b H ψ))
    {F : TorusField (b * N) → ℂ} (hF : MemLp F 2 (gibbsLaw H))
    (i : TorusSite N) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ᵐ ψ ∂ν,
      let K := conditionalLaw b H ψ
      let S (φ : TorusField (b * N)) := (blockAvg b N *ᵥ φ) i
      MemLp S 2 K ∧ (∫⁻ φ, ‖(S φ - ∫ x, S x ∂K : ℝ)‖ₑ ^ 2 ∂K) ≤ ENNReal.ofReal (B ^ 2)) :
    MemLp (fun ψ => classicalGrad (fun z => ∫ φ, F φ ∂conditionalLaw b H z) ψ i) 2 ν := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hH.isProbabilityMeasure
  let S (φ : TorusField (b * N)) := (blockAvg b N *ᵥ φ) i
  let D (ψ : TorusField N) := classicalGrad (fun z => ∫ φ, F φ ∂conditionalLaw b H z) ψ i
  have hd : AEStronglyMeasurable D ν :=
    (measurable_fderiv_apply_const (𝕜 := ℝ) (fun z => ∫ φ, F φ ∂conditionalLaw b H z)
      (Pi.single i 1)).aestronglyMeasurable
  have hDeriv := (conditional_mean_differentiable hH (hF.integrable (by norm_num))).2
  let f (φ : TorusField (b * N)) := ‖F φ‖ₑ ^ 2
  let K := conditionalLaw b H
  have hf : AEMeasurable f (ν.bind K) :=
    hMarg.symm ▸ hF.aestronglyMeasurable.aemeasurable.enorm.pow_const _
  have hfin : (∫⁻ ψ, ∫⁻ φ, f φ ∂K ψ ∂ν) ≠ ∞ := by
    rw [← Measure.lintegral_bind hK.aemeasurable hf, hMarg]
    exact TwoGrad.scalar_sqNorm_ne_top hF
  have hfψ : ∀ᵐ ψ ∂ν, MemLp F 2 (K ψ) := by
    have hh : MemLp F 2 (ν.bind K) := hMarg.symm ▸ hF
    filter_upwards [hK.aemeasurable.ae_of_bind hh.aestronglyMeasurable.aemeasurable,
      ae_lt_top' ((Measure.aemeasurable_lintegral hf).comp_aemeasurable hK.aemeasurable) hfin]
      with ψ hm htop
    change eLpNorm F 2 (K ψ) < ∞
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) htop.ne
  apply memLp_conditional_score_pairing hK hMarg hF hd (S := fun ψ φ => S φ - ∫ x, S x ∂K ψ)
  filter_upwards [hS, hfψ] with ψ hs hfp
  let : IsProbabilityMeasure (K ψ) := hp ψ
  let a := ∫ x, S x ∂K ψ
  have hc : MemLp (fun φ => S φ - a) 2 (K ψ) := hs.1.sub (memLp_const a)
  have hcC : MemLp (fun φ => ((S φ - a : ℝ) : ℂ)) 2 (K ψ) := Complex.ofRealCLM.comp_memLp' hc
  have hsq : sqNorm (K ψ) (fun φ => ((S φ - a : ℝ) : ℂ)) ≤ ENNReal.ofReal (B ^ 2) := by
    unfold sqNorm
    have he (φ : TorusField (b * N)) : ‖((S φ - a : ℝ) : ℂ)‖ₑ = ‖S φ - a‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
    simp_rw [he]
    exact hs.2
  refine ⟨hcC, cubic_sqrt_toReal_le hB hsq, ?_⟩
  have hh : D ψ =
      (∫ φ, (S φ - ψ i) • F φ ∂K ψ) - (∫ φ, S φ - ψ i ∂K ψ) • (∫ φ, F φ ∂K ψ) :=
    hDeriv ψ i
  exact hh.trans (covariance_center hfp hs.1 (ψ i))

end Phi44.Proofs.S12Step
