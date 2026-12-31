module

public import Phi44.Proofs.S8b.Exports.Wave
public import Phi44.Proofs.S8b.Exports.GibbsParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Generator pairing with a linear wave

The generator and the normalized wave are given at paper lines 2476–2478.
The pairing `⟨Y, -𝓛Y⟩ = 1` is the first identity on line 2629.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- On a wave, the second-order term of the generator is zero. -/
public theorem exports_generator_wave (H : TorusField N → ℝ) (j : TorusSite N) (φ : TorusField N) :
    generator H (wave j) φ = -∑ x, (sitePartial x H φ : ℂ) * waveCoeff j x := by
  have hp (x : TorusSite N) : partialAt (wave j) x = fun _ => waveCoeff j x :=
    funext (exports_partialAt_wave j x)
  simp only [generator, hp]
  simp only [partialAt, fderiv_const_apply, zero_apply, zero_sub, Finset.sum_neg_distrib]

/-- The (L^2) Gibbs pairing of a wave with minus its generator is one. -/
public theorem exports_wave_generator_pair (H : TorusField N → ℝ)
    (hH : Differentiable ℝ H) (hμ : HasGibbsDensity H) (j : TorusSite N)
    (hY : MemLp (wave j) 2 (gibbsLaw H))
    (hS : ∀ x, MemLp (sitePartial x H) 2 (gibbsLaw H)) :
    l2Inner (gibbsLaw H) (wave j) (-generator H (wave j)) = 1 := by
  let : IsProbabilityMeasure (gibbsLaw H) := hμ.isProbabilityMeasure
  have hp (x : TorusSite N) : partialAt (wave j) x = fun _ => waveCoeff j x :=
    funext (exports_partialAt_wave j x)
  have hc : MemLp (fun φ => conj (wave j φ)) 2 (gibbsLaw H) :=
    hY.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (ae_of_all _ fun φ => (Complex.norm_conj (wave j φ)).symm)
  have hsc (x : TorusSite N) : MemLp (fun φ => (sitePartial x H φ : ℂ)) 2 (gibbsLaw H) :=
    (hS x).congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable (hS x).aestronglyMeasurable)
      (ae_of_all _ fun φ => (Complex.norm_real (sitePartial x H φ)).symm)
  rw [exports_generator_pairing hH hμ ((exports_wave_contDiff j).differentiable (by simp))
    (fun x => by rw [hp]; exact differentiable_const _)]
  · unfold l2InnerField classicalGrad
    simp only [hp, integral_const, probReal_univ, one_smul]
    have hn (z : ℂ) : conj z * z = (‖z‖ ^ 2 : ℝ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hn, ← Complex.ofReal_sum]
    congr 1
    have hs := exports_sqNormField_wave (μ := gibbsLaw H) j
    simp only [sqNormField, classicalGrad, hp, lintegral_const, measure_univ, mul_one] at hs
    have hr : ENNReal.ofReal (∑ x : TorusSite N, ‖waveCoeff j x‖ ^ 2) = 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact hs
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _), ENNReal.toReal_one] using
      congrArg ENNReal.toReal hr
  · intro x
    simp only [hp]
    exact (hc.integrable (by norm_num)).mul_const _
  · intro x
    simp only [hp]
    exact integrable_const _
  · intro x
    simp only [hp, partialAt, fderiv_const_apply, zero_apply, mul_zero]
    exact integrable_zero _ _ _
  · intro x
    simp only [hp]
    exact hc.integrable_mul ((hsc x).mul_const _)

private theorem exports_sitePartial_smooth {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    (x : TorusSite N) : ContDiff ℝ ∞ (sitePartial x H) :=
  (hH.fderiv_right (by simp)).clm_apply contDiff_const

private theorem exports_sitePartial_sitePartial {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    (φ : TorusField N) (x y : TorusSite N) :
    sitePartial x (sitePartial y H) φ = hessian H φ x y := by
  have hd := hH.differentiable_iteratedFDeriv (m := 1) (by simp)
  change fderiv ℝ (fun ψ => fderiv ℝ H ψ (Pi.single y 1)) φ (Pi.single x 1) = _
  simp only [hessian, Matrix.of_apply, derivEntry]
  rw [(hd φ).iteratedFDeriv_succ_apply_left' (m := fun i => Pi.single (![x, y] i) 1)]
  simp only [Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ, iteratedFDeriv_one_apply]

private theorem exports_hasFDerivAt_generator_wave {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    (j : TorusSite N) (φ : TorusField N) :
    HasFDerivAt (generator H (wave j))
      (-(∑ y, waveCoeff j y • Complex.ofRealCLM.comp (fderiv ℝ (sitePartial y H) φ))) φ := by
  classical
  have h (y : TorusSite N) (_ : y ∈ (Finset.univ : Finset (TorusSite N))) :
      HasFDerivAt (fun ψ => waveCoeff j y * (sitePartial y H ψ : ℂ))
        (waveCoeff j y • Complex.ofRealCLM.comp (fderiv ℝ (sitePartial y H) φ)) φ :=
    (Complex.ofRealCLM.hasFDerivAt.comp φ
      ((exports_sitePartial_smooth hH y).differentiable (by simp) φ).hasFDerivAt).const_mul _
  have he : generator H (wave j) = -(∑ y, fun ψ => waveCoeff j y * (sitePartial y H ψ : ℂ)) := by
    funext ψ
    simp only [Pi.neg_apply, Finset.sum_apply, exports_generator_wave, mul_comm]
  rw [he]
  exact (HasFDerivAt.sum h).neg

/-- Differentiating the wave generator once gives the Hessian applied to the wave coefficient. -/
public theorem exports_partialAt_generator_wave {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    (j x : TorusSite N) (φ : TorusField N) :
    partialAt (generator H (wave j)) x φ =
      -∑ y, (hessian H φ x y : ℂ) * waveCoeff j y := by
  unfold partialAt
  rw [(exports_hasFDerivAt_generator_wave hH j φ).fderiv]
  simp only [neg_apply, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  change waveCoeff j y * (sitePartial x (sitePartial y H) φ : ℂ) = _
  rw [exports_sitePartial_sitePartial hH, mul_comm]

/-- The expected Hessian identity on line 2629, with score and Hessian integrability. -/
public theorem exports_sqNorm_generator_wave {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    (hμ : HasGibbsDensity H) (j : TorusSite N)
    (hS : ∀ x, MemLp (sitePartial x H) 2 (gibbsLaw H))
    (hD : ∀ x y, Integrable (fun φ => hessian H φ x y) (gibbsLaw H)) :
    (((sqNorm (gibbsLaw H) (generator H (wave j))).toReal : ℝ) : ℂ) =
      ∫ φ, ∑ x, ∑ y, conj (waveCoeff j x) * ((hessian H φ x y : ℂ) * waveCoeff j y)
        ∂gibbsLaw H := by
  classical
  let : IsProbabilityMeasure (gibbsLaw H) := hμ.isProbabilityMeasure
  let G := generator H (wave j)
  have hcS (x : TorusSite N) : MemLp (fun φ => (sitePartial x H φ : ℂ)) 2 (gibbsLaw H) :=
    (hS x).congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable (hS x).aestronglyMeasurable)
      (ae_of_all _ fun φ => (Complex.norm_real (sitePartial x H φ)).symm)
  have hGlp : MemLp G 2 (gibbsLaw H) := by
    rw [show G = _ from funext (exports_generator_wave H j)]
    exact (memLp_finsetSum _ (fun x _ => (hcS x).mul_const (waveCoeff j x))).neg
  have hGc : MemLp (fun φ => conj (G φ)) 2 (gibbsLaw H) :=
    hGlp.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hGlp.aestronglyMeasurable)
      (ae_of_all _ fun φ => (Complex.norm_conj (G φ)).symm)
  have hGdiff : Differentiable ℝ G := fun φ =>
    (exports_hasFDerivAt_generator_wave hH j φ).differentiableAt
  have hp (x : TorusSite N) : partialAt (wave j) x = fun _ => waveCoeff j x :=
    funext (exports_partialAt_wave j x)
  have hg (x : TorusSite N) : Integrable (partialAt G x) (gibbsLaw H) := by
    rw [show partialAt G x = _ from funext (exports_partialAt_generator_wave hH j x)]
    exact (integrable_finsetSum _ fun y _ =>
      (Complex.ofRealCLM.integrable_comp (hD x y)).mul_const (waveCoeff j y)).neg
  have hip := exports_generator_pairing (hH.differentiable (by simp)) hμ hGdiff
    (fun x => by rw [hp]; exact differentiable_const _)
    (fun x => by rw [hp]; exact (hGc.integrable (by norm_num)).mul_const _)
    (fun x => by
      rw [hp]
      exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hg x)).mul_const _)
    (fun x => by simp only [hp, partialAt, fderiv_const_apply, zero_apply, mul_zero]; exact integrable_zero _ _ _)
    (fun x => by rw [hp]; exact hGc.integrable_mul ((hcS x).mul_const _))
  have hnorm : (sqNorm (gibbsLaw H) G).toReal = ∫ φ, ‖G φ‖ ^ 2 ∂gibbsLaw H := by
    rw [sqNorm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hGlp.aestronglyMeasurable.norm.pow 2)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hl (φ : TorusField N) : conj (G φ) * (-G φ) = -((‖G φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_neg, mul_comm (conj (G φ)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change (∫ φ, conj (G φ) * (-G φ) ∂gibbsLaw H) =
    ∫ φ, ∑ x, conj (partialAt G x φ) * partialAt (wave j) x φ ∂gibbsLaw H at hip
  simp only [hp, hl, integral_neg] at hip
  have hreal := Complex.ofRealCLM.integral_comp_comm (hGlp.integrable_norm_pow (p := 2) (by decide))
  change (∫ φ, ((‖G φ‖ ^ 2 : ℝ) : ℂ) ∂gibbsLaw H) =
    (((∫ φ, ‖G φ‖ ^ 2 ∂gibbsLaw H) : ℝ) : ℂ) at hreal
  rw [hreal, ← hnorm] at hip
  have hright (φ : TorusField N) :
      ∑ x, conj (partialAt G x φ) * waveCoeff j x =
        -∑ x, ∑ y, conj (waveCoeff j x) * ((hessian H φ x y : ℂ) * waveCoeff j y) := by
    simp only [G, exports_partialAt_generator_wave hH, map_neg, map_sum, map_mul, Complex.conj_ofReal,
      neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hsymm : hessian H φ x y = hessian H φ y x := by
      simp only [hessian, Matrix.of_apply, derivEntry]
      have h := (hH.contDiffAt (x := φ)).isSymmSndFDerivAt (by simp)
      convert h.iteratedFDeriv_cons (v := Pi.single x 1) (w := Pi.single y 1) using 2 <;>
        (funext i; fin_cases i <;> rfl)
    rw [hsymm]
    ring
  simp_rw [hright, integral_neg] at hip
  exact neg_injective hip

end Phi44.Proofs
