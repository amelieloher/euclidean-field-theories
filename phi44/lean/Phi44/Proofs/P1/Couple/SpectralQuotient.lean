module

public import Phi44.Proofs.S1011.Cov.TorusDensity
public import Phi44.Proofs.P1.Couple.TorusMultiplier

/-! Spectral weights and kernels under the momentum quotient,
with the Brillouin-zone normalization at paper lines 3356–3358. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Complex
open scoped ENNReal ComplexConjugate

/-- The characters on the momentum torus have the paper's phase on
the Brillouin zone. -/
public theorem coupling_fourier_quotient (z : Site) (p : Fin 4 → ℝ) :
    mFourier z (covariance_momentumQuotient p) = exp ((momentumDot p z : ℂ) * I) := by
  simp only [mFourier, ContinuousMap.coe_mk, covariance_momentumQuotient, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  unfold momentumDot
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem quotient_measurable : Measurable covariance_momentumQuotient :=
  Measurable.of_eval fun i => AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)

/-- The squared modulus of the torus test polynomial is the squared
modulus of the paper's Fourier transform of the real test. -/
public theorem coupling_fourier_test_norm (v : Site →₀ ℝ) (p : Fin 4 → ℝ) :
    ‖v.sum (fun x c => (c : ℂ) * mFourier x (covariance_momentumQuotient p))‖ =
      ‖latticeFourier v p‖ := by
  have he : v.sum (fun x c => (c : ℂ) * mFourier x (covariance_momentumQuotient p)) =
      conj (latticeFourier v p) := by
    unfold latticeFourier Finsupp.sum
    simp only [map_sum, map_mul, conj_ofReal, coupling_fourier_quotient, ← exp_conj, map_neg, conj_I,
      mul_neg, neg_neg, mul_comm I]
  rw [he, Complex.norm_conj]

/-- Pulling a measurable test back to the Brillouin zone gives the factor
((2π)^{-4}) when integrating against probability Haar measure. -/
public theorem coupling_integral_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : UnitAddTorus (Fin 4) → E) (hF : AEStronglyMeasurable F volume) :
    (∫ q, F q) = ((2 * Real.pi)⁻¹ ^ 4 : ℝ) • ∫ p in brillouinZone, F (covariance_momentumQuotient p) := by
  let c : ℝ := (2 * Real.pi) ^ 4
  have hc : 0 < c := by dsimp only [c]; positivity
  have hm : AEStronglyMeasurable F ((volume.restrict brillouinZone).map covariance_momentumQuotient) := by
    rw [covariance_brillouin_quotient_map]
    exact hF.smul_measure (ENNReal.ofReal c)
  rw [← integral_map quotient_measurable.aemeasurable hm, covariance_brillouin_quotient_map,
    integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_smul]
  rw [inv_pow]
  change _ = (c⁻¹ * c) • _
  rw [inv_mul_cancel₀ hc.ne', one_smul]

/-- The torus kernel with density (H) is the integral of the cosine
of the difference of the phases against its Brillouin representative. -/
public theorem coupling_spectralKernel_quotient
    {H : UnitAddTorus (Fin 4) → ℝ} (hH : Measurable H)
    {G : (Fin 4 → ℝ) → ℝ} (hG : IntegrableOn G brillouinZone)
    (hpos : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ G p)
    (he : ∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = G p)
    (x y : Site) :
    coupling_spectralKernel (volume.withDensity fun p => ENNReal.ofReal (H p)) (fun _ => 1) x y =
      (2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, Real.cos (momentumDot p (x - y)) * G p) := by
  unfold coupling_spectralKernel
  simp only [ofReal_one, one_mul]
  let f (q : UnitAddTorus (Fin 4)) :=
    (ENNReal.ofReal (H q)).toReal • (conj (mFourier x q) * mFourier y q)
  have hf : Measurable f :=
    hH.ennreal_ofReal.ennreal_toReal.smul
      ((Complex.continuous_conj.measurable.comp (mFourier x).continuous.measurable).mul
        (mFourier y).continuous.measurable)
  rw [integral_withDensity_eq_integral_toReal_smul hH.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change (∫ q, f q).re = _
  rw [coupling_integral_quotient f hf.aestronglyMeasurable, Complex.real_smul]
  dsimp only [f]
  have hphase (p : Fin 4 → ℝ) :
      conj (mFourier x (covariance_momentumQuotient p)) * mFourier y (covariance_momentumQuotient p) =
        exp ((momentumDot p (y - x) : ℂ) * I) := by
    rw [← mFourier_neg, ← mFourier_add, neg_add_eq_sub, coupling_fourier_quotient]
  simp_rw [hphase]
  have hInt : Integrable (fun p => (G p : ℂ) * exp ((momentumDot p (y - x) : ℂ) * I))
      (volume.restrict brillouinZone) := by
    have hc : Continuous (fun p => exp ((momentumDot p (y - x) : ℂ) * I)) := by
      unfold momentumDot
      fun_prop
    refine hG.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable).mul hc.aestronglyMeasurable) ?_
    filter_upwards [hpos] with p hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have heInt :
      (∫ p in brillouinZone, ((ENNReal.ofReal (H (covariance_momentumQuotient p))).toReal : ℝ) •
        exp ((momentumDot p (y - x) : ℂ) * I)) =
      ∫ p in brillouinZone, (G p : ℂ) * exp ((momentumDot p (y - x) : ℂ) * I) := by
    apply integral_congr_ae
    filter_upwards [he, hpos] with p hp hp'
    rw [hp, ENNReal.toReal_ofReal hp', Complex.real_smul]
  have hre := integral_re hInt
  change (∫ p in brillouinZone, ((G p : ℂ) * exp ((momentumDot p (y - x) : ℂ) * I)).re) =
    (∫ p in brillouinZone, (G p : ℂ) * exp ((momentumDot p (y - x) : ℂ) * I)).re at hre
  rw [heInt, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ← hre]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  have hneg : momentumDot p (y - x) = -momentumDot p (x - y) := by
    rw [← neg_sub x y]
    simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re,
    hneg, Real.cos_neg, mul_comm]

end Phi44.Proofs
