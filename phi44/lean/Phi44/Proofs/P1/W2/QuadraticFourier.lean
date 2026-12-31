module

public import Phi44.Defs.P1.GaussianCoupling
public import Phi44.Defs.S1011.Spectral
public import Phi44.Defs.S9.FiniteVolume
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fourier representation of the variance of a finite pairing (paper line 3415). -/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace Phi44.Proofs.W2

private theorem momentumDot_sub (p : Fin 4 → ℝ) (x y : Site) :
    momentumDot p (x - y) = momentumDot p x - momentumDot p y := by
  simp only [momentumDot, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

private theorem real_part_phase (p : Fin 4 → ℝ) (x y : Site) (a b : ℝ) :
    (((a : ℂ) * Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))) *
      conj ((b : ℂ) * Complex.exp (-(Complex.I * (momentumDot p y : ℂ))))).re =
      a * b * Real.cos (momentumDot p (x - y)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  have he : -(Complex.I * (momentumDot p x : ℂ)) + -(-Complex.I * (momentumDot p y : ℂ)) =
      ((-momentumDot p (x - y) : ℝ) : ℂ) * Complex.I := by
    rw [momentumDot_sub]
    push_cast
    ring
  rw [mul_mul_mul_comm, ← Complex.exp_add, he, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The squared modulus of the Fourier transform is the cosine expansion
of the associated autocorrelation. -/
theorem latticeFourier_normSq (v : Site →₀ ℝ) (p : Fin 4 → ℝ) :
    ‖latticeFourier v p‖ ^ 2 =
      ∑ x ∈ v.support, ∑ y ∈ v.support, v x * v y * Real.cos (momentumDot p (x - y)) := by
  let E (x : Site) := (v x : ℂ) * Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))
  change ‖∑ x ∈ v.support, E x‖ ^ 2 = _
  have h := congrArg Complex.re (Complex.mul_conj' (∑ x ∈ v.support, E x))
  rw [← Complex.ofReal_pow, Complex.ofReal_re, map_sum, Finset.sum_mul] at h
  rw [← h]
  simp_rw [Finset.mul_sum, Complex.re_sum, E, real_part_phase]

private theorem integrable_cos_mul {f : (Fin 4 → ℝ) → ℝ} (hf : IntegrableOn f brillouinZone)
    (x : Site) : IntegrableOn (fun p => Real.cos (momentumDot p x) * f p) brillouinZone := by
  apply hf.bdd_mul
  · have hm : Continuous (fun p => momentumDot p x) := by unfold momentumDot; fun_prop
    exact (Real.continuous_cos.comp hm).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (momentumDot p x)

/-- The quadratic form of an integrable lattice spectral density is the
integral of that density against the squared Fourier modulus. -/
theorem quadraticFourier {G : (Fin 4 → ℝ) → ℝ} (hG : IntegrableOn G brillouinZone)
    (v : Site →₀ ℝ) :
    gaussianQuadratic (fun x y => ∫ p in brillouinZone,
      Real.cos (momentumDot p (x - y)) * G p) v =
      ∫ p in brillouinZone, ‖latticeFourier v p‖ ^ 2 * G p := by
  simp only [gaussianQuadratic, Finsupp.sum]
  simp_rw [latticeFourier_normSq, Finset.sum_mul]
  have hi (x y : Site) : IntegrableOn (fun p => v x * v y * Real.cos (momentumDot p (x - y)) * G p)
      brillouinZone := by
    simp_rw [mul_assoc (v x * v y)]
    exact (integrable_cos_mul hG (x - y)).const_mul _
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  apply Finset.sum_congr rfl
  intro y _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => (mul_assoc _ _ _).symm

private theorem twoPoint_cos {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (x : Site) :
    twoPoint g x = (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone,
      Real.cos (momentumDot p x) * G p := by
  let F (p : Fin 4 → ℝ) := Complex.exp (Complex.I * (momentumDot p x : ℂ)) * (G p : ℂ)
  have hi : IntegrableOn F brillouinZone := by
    have hbase := Complex.ofRealCLM.integrable_comp hG.1
    have hm : Continuous (fun p => momentumDot p x) := by unfold momentumDot; fun_prop
    have he : Continuous (fun p : Fin 4 → ℝ => Complex.exp (Complex.I * (momentumDot p x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hm))
    apply hbase.bdd_mul he.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h := congrArg Complex.re (hG.2.2 x)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  change twoPoint g x = _ * (∫ p in brillouinZone, F p).re at h
  have hRe := integral_re hi
  change (∫ p in brillouinZone, (F p).re) = (∫ p in brillouinZone, F p).re at hRe
  rw [← hRe] at h
  rw [h]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    change (F p).re = _
    rw [show (F p).re = (Complex.exp (Complex.I * (momentumDot p x : ℂ))).re * G p by
      dsimp only [F]
      rw [mul_comm, Complex.re_ofReal_mul, mul_comm (G p)], mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

/-- The Fourier formula for the critical covariance quadratic form from the
definition of spectral density, with its normalization as in line 3415. -/
theorem criticalQuadraticFourier {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (v : Site →₀ ℝ) :
    gaussianQuadratic (fun x y => twoPoint g (x - y)) v =
      (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, ‖latticeFourier v p‖ ^ 2 * G p := by
  rw [← quadraticFourier hG.1 v]
  simp only [gaussianQuadratic, Finsupp.sum, twoPoint_cos hG, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- The quadratic form of the lattice Green function, with the same Fourier
normalization as the critical form. -/
theorem freeQuadraticFourier {ν : ℝ}
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) (v : Site →₀ ℝ) :
    gaussianQuadratic (fun x y => ν⁻¹ * latticeGreen (x - y)) v =
      (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone,
        ‖latticeFourier v p‖ ^ 2 * (ν⁻¹ * (latticeSymbol p)⁻¹) := by
  rw [← quadraticFourier (hω.const_mul ν⁻¹) v]
  simp only [gaussianQuadratic, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have he (p : Fin 4 → ℝ) : Real.cos (momentumDot p (x - y)) * (ν⁻¹ * (latticeSymbol p)⁻¹) =
      ν⁻¹ * (Real.cos (momentumDot p (x - y)) / latticeSymbol p) := by rw [div_eq_mul_inv]; ring
  simp_rw [he, integral_const_mul, latticeGreen]
  ring

private theorem isFreeState_integrable_mul {g : ℝ} (h : IsFreeState g (criticalMass g) (criticalLaw g))
    (x y : Site) : Integrable (fun φ => φ x * φ y) (criticalLaw g) := by
  classical
  let S : Finset Site := {x, y}
  let ix : S := ⟨x, Finset.mem_insert_self _ _⟩
  let iy : S := ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let F (z : S → ℝ) := z ix * z iy
  have hF : Continuous F := (continuous_apply ix).mul (continuous_apply iy)
  have hp : PolyBounded F := by
    refine ⟨1, 2, fun z => ?_⟩
    have hb (i : S) : |z i| ≤ 1 + ∑ j : S, |z j| :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    simpa only [F, abs_mul, one_mul, pow_two] using
      mul_le_mul (hb ix) (hb iy) (abs_nonneg _) (by positivity)
  exact (h.2 S F hF hp).1

private theorem criticalPair_eq_twoPoint {g : ℝ} (h : IsTranslationInvariant (criticalLaw g)) (x y : Site) :
    ∫ φ, φ x * φ y ∂criticalLaw g = twoPoint g (x - y) := by
  have hs : Measurable (shiftField y) := Measurable.of_eval fun w => measurable_pi_apply (w + y)
  let f (φ : Field) := φ 0 * φ (x - y)
  have hf : Measurable f := (measurable_pi_apply 0).mul (measurable_pi_apply (x - y))
  have he := integral_map (μ := criticalLaw g) hs.aemeasurable hf.aestronglyMeasurable
  rw [h y] at he
  change (∫ φ, f φ ∂criticalLaw g) = ∫ φ, f (shiftField y φ) ∂criticalLaw g at he
  rw [twoPoint, show (fun φ : Field => φ 0 * φ (x - y)) = f from rfl, he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun φ => by simp only [f, shiftField, zero_add, sub_add_cancel, mul_comm]

/-- The critical quadratic form is the second moment of the finite pairing.
Both integrations in the expansion are justified by the local moment assertion. -/
theorem criticalPairing_secondMoment {g : ℝ}
    (h : IsFreeState g (criticalMass g) (criticalLaw g)) (hshift : IsTranslationInvariant (criticalLaw g))
    (v : Site →₀ ℝ) :
    ∫ φ, finsuppPairing v φ ^ 2 ∂criticalLaw g = gaussianQuadratic (fun x y => twoPoint g (x - y)) v := by
  have hi (x y : Site) : Integrable (fun φ => v x * v y * (φ x * φ y)) (criticalLaw g) :=
    (isFreeState_integrable_mul h x y).const_mul _
  simp only [finsuppPairing, gaussianQuadratic, Finsupp.sum, pow_two]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_mul_mul_comm (v _) _ (v _)]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_const_mul, criticalPair_eq_twoPoint hshift]

private theorem integrable_fourierNormSq_mul {G : (Fin 4 → ℝ) → ℝ}
    (hG : IntegrableOn G brillouinZone) (v : Site →₀ ℝ) :
    IntegrableOn (fun p => ‖latticeFourier v p‖ ^ 2 * G p) brillouinZone := by
  simp_rw [latticeFourier_normSq, Finset.sum_mul]
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_
  simp_rw [mul_assoc (v x * v y)]
  exact (integrable_cos_mul hG (x - y)).const_mul _

private theorem gaussianPairing_secondMoment {P : Measure Field} {K : Site → Site → ℝ}
    (hP : IsCenteredGaussianField P K) (v : Site →₀ ℝ) :
    ∫ φ, finsuppPairing v φ ^ 2 ∂P = gaussianQuadratic K v := by
  have hm : Measurable (finsuppPairing v) := by
    change Measurable fun φ : Field => ∑ x ∈ v.support, v x * φ x
    exact Finset.measurable_sum _ fun x _ => (measurable_pi_apply x).const_mul _
  obtain ⟨hn, hlaw⟩ := hP.2.2 v
  have he := integral_map (μ := P) (f := fun x : ℝ => x ^ 2)
    hm.aemeasurable (by fun_prop)
  rw [hlaw] at he
  have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 (Real.toNNReal (gaussianQuadratic K v)))
    (X := id) aemeasurable_id (by simp)
  rw [variance_id_gaussianReal] at hv
  simpa only [Real.coe_toNNReal _ hn, id_eq] using he.symm.trans hv.symm

/-- The difference of second moments of the two finite pairings, in the
Fourier form of paper line 3415. The Fourier weight is written as the
literal difference of densities, so the formula is defined also at zero. -/
theorem pairedSecondMomentDifference {g ν : ℝ} {P : Measure Field} {G : (Fin 4 → ℝ) → ℝ}
    (h : IsFreeState g (criticalMass g) (criticalLaw g)) (hshift : IsTranslationInvariant (criticalLaw g))
    (hG : IsCriticalSpectralDensity g G)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone)
    (hP : IsCenteredGaussianField P (fun x y => ν⁻¹ * latticeGreen (x - y))) (v : Site →₀ ℝ) :
    (∫ φ, finsuppPairing v φ ^ 2 ∂criticalLaw g) - (∫ ψ, finsuppPairing v ψ ^ 2 ∂P) =
      (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone,
        ‖latticeFourier v p‖ ^ 2 * (G p - ν⁻¹ * (latticeSymbol p)⁻¹) := by
  rw [criticalPairing_secondMoment h hshift, gaussianPairing_secondMoment hP,
    criticalQuadraticFourier hG, freeQuadraticFourier hω, ← mul_sub]
  simp_rw [mul_sub]
  rw [integral_sub (integrable_fourierNormSq_mul hG.1 v)
    (integrable_fourierNormSq_mul (hω.const_mul ν⁻¹) v)]
  ring

end Phi44.Proofs.W2
