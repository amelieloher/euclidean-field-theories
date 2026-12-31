module

public import Phi44.Proofs.S12.Transfers.Tweedie
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Phi44.Proofs.Foundations.S7.Bg.Gaussian
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Density
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Mixture density and conditional means

The marginal and tested conditional mean of a translated Gaussian kernel,
as used in the Tweedie step at paper line 4054.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ContDiff

namespace Phi44.Proofs.Transfers

variable {X Y : Type*} [MeasurableSpace X] [Fintype Y]

/-- A translate has the same normalizing constant as the centered Gaussian. -/
public theorem shiftedGaussian_density [DecidableEq Y] {S : Matrix Y Y ℝ} (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Y → ℝ,
      (multivariateGaussian 0 S).map (fun ξ => z + WithLp.ofLp ξ) =
        volume.withDensity (fun y => ENNReal.ofReal (c * Real.exp (gaussianLogLikelihood S⁻¹ y z))) := by
  obtain ⟨c, hc, h⟩ := firstNoise_gaussian_density hS
  refine ⟨c, hc, fun z => ?_⟩
  let e := MeasurableEquiv.addLeft z
  have he : (volume : Measure (Y → ℝ)).map e = volume :=
    (measurePreserving_add_left _ z).map_eq
  change (multivariateGaussian 0 S).map (e ∘ WithLp.ofLp) = _
  rw [← Measure.map_map e.measurable (WithLp.measurable_ofLp _ _), h,
    map_withDensity_equiv e _ _, he]
  congr 1
  funext y
  have hei : e.symm y = y - z := by
    change -z + y = y - z
    abel
  rw [Function.comp_apply, hei]
  simp only [gaussianLogLikelihood, neg_dotProduct]

/-- Integrating a bounded likelihood against integrable data yields a
continuous density-weighted mean. -/
public theorem continuous_likelihoodMean (μ : Measure X) {f : X → ℂ} (hf : Integrable f μ)
    (k : X → (Y → ℝ) → ℝ) (hk : Measurable (Function.uncurry k))
    (hkc : ∀ x, Continuous (k x)) {c : ℝ} (hkb : ∀ x y, ‖k x y‖ ≤ c) :
    Continuous (fun y => ∫ x, (k x y : ℂ) * f x ∂μ) := by
  refine continuous_of_dominated (bound := fun x => c * ‖f x‖) (fun y => ?_) (fun y => ?_)
    (hf.norm.const_mul _) (ae_of_all _ fun x => (Complex.continuous_ofReal.comp (hkc x)).mul continuous_const)
  · exact ((hk.comp measurable_prodMk_right).complex_ofReal.aestronglyMeasurable).mul hf.1
  · exact ae_of_all _ fun x => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hkb x y) (norm_nonneg _)

/-- Pairing through a kernel with a bounded density can be evaluated by
integrating the density-weighted mean against the terminal test. -/
public theorem likelihood_pairing (μ : Measure X) [IsFiniteMeasure μ]
    (k : X → (Y → ℝ) → ℝ) (hk : Measurable (Function.uncurry k))
    (P : X → Measure (Y → ℝ))
    (hP : ∀ x, P x = volume.withDensity (fun y => ENNReal.ofReal (k x y)))
    {c : ℝ} (hkb : ∀ x y, 0 ≤ k x y ∧ k x y ≤ c)
    {f : X → ℂ} (hf : Integrable f μ) {ψ : (Y → ℝ) → ℂ} (hψ : Integrable ψ volume) :
    (∫ x, f x * (∫ y, ψ y ∂P x) ∂μ) =
      ∫ y, (∫ x, (k x y : ℂ) * f x ∂μ) * ψ y := by
  let U (x : X) (y : Y → ℝ) := f x * ((k x y : ℂ) * ψ y)
  have hU : Integrable (Function.uncurry U) (μ.prod volume) := by
    refine ((hf.norm.mul_prod hψ.norm).const_mul c).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (hf.1.comp_fst.mul (hk.complex_ofReal.aestronglyMeasurable.mul hψ.1.comp_snd))
    · change ‖f p.1 * ((k p.1 p.2 : ℂ) * ψ p.2)‖ ≤ c * (‖f p.1‖ * ‖ψ p.2‖)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hkb _ _).1, ← mul_left_comm]
      gcongr
      exact (hkb _ _).2
  calc
    _ = ∫ x, ∫ y, U x y ∂(volume : Measure (Y → ℝ)) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change f x * (∫ y, ψ y ∂P x) = ∫ y, U x y
      rw [hP, integral_withDensity_eq_integral_toReal_smul, ← integral_const_mul]
      · simp only [ENNReal.toReal_ofReal (hkb x _).1, U, Complex.real_smul]
      · exact (hk.comp measurable_prodMk_left).ennreal_ofReal
      · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    _ = ∫ y, ∫ x, U x y ∂μ := integral_integral_swap hU
    _ = _ := integral_congr_ae (ae_of_all _ fun y => by
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp only [U]; ring)

/-- Continuous density-weighted means are identified by their compact tests. -/
public theorem eq_of_compact_pairing {f g : (Y → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ ψ : (Y → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, f y * (ψ y : ℂ)) = ∫ y, g y * (ψ y : ℂ)) : f = g := by
  apply (Continuous.ae_eq_iff_eq volume hf hg).mp
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro ψ hψ hc
  simpa only [Complex.real_smul, mul_comm] using h ψ hψ hc

end Phi44.Proofs.Transfers
