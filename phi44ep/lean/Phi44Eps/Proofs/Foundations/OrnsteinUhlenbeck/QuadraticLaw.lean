module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The law with a quadratic energy

For `U(k) = ½⟨k - a, A (k - a)⟩ + c` with a positive definite matrix `A`, normalised, the law `e^{-U}` is Gaussian with the mean `a` and the covariance `A⁻¹`, and `∂U(k) = A (k - a)`
(paper `paper/phi44eps.tex`, line 8353).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.OrnsteinUhlenbeck

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The gradient of a quadratic energy. -/
theorem spinGradient_quadratic {A : Matrix X X ℝ} (hA : A.PosDef) (a : X → ℝ) (c : ℝ) (k : X → ℝ) :
    spinGradient (fun k => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c) k = A *ᵥ (k - a) := by
  funext x
  have hd : DifferentiableAt ℝ (fun k : X → ℝ => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c) k := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hs (v w : X → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
    have h : Aᵀ = A := by simpa using hA.isHermitian.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]
  let e : X → ℝ := Pi.single x 1
  have h1 : HasDerivAt (fun r : ℝ => (k + r • e - a) ⬝ᵥ (A *ᵥ (k + r • e - a)) / 2 + c) (e ⬝ᵥ (A *ᵥ (k - a))) 0 := by
    have h2 : (fun r : ℝ => (k + r • e - a) ⬝ᵥ (A *ᵥ (k + r • e - a)) / 2 + c) =
        fun r : ℝ => (e ⬝ᵥ (A *ᵥ e) / 2) * r ^ 2 + (e ⬝ᵥ (A *ᵥ (k - a))) * r + ((k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c) := by
      funext r
      rw [show k + r • e - a = (k - a) + r • e by abel, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, hs (k - a) e]
      simp only [smul_eq_mul]
      ring
    rw [h2]
    have h3 := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (e ⬝ᵥ (A *ᵥ e) / 2)).add ((hasDerivAt_id (0 : ℝ)).const_mul (e ⬝ᵥ (A *ᵥ (k - a))))).add_const ((k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c)
    simpa using h3
  have h4 := hd.lineDeriv_eq_fderiv (v := e)
  rw [lineDeriv, h1.deriv] at h4
  rw [spinGradient, ← h4]
  exact single_one_dotProduct _ _

/-! ### The density of the standard law -/

omit [DecidableEq X] in
private theorem pi_withDensity_real (f : X → ℝ → ℝ) (hi : ∀ i, Integrable (f i)) (hp : ∀ i z, 0 ≤ f i z) :
    Measure.pi (fun i => volume.withDensity (fun z => ENNReal.ofReal (f i z))) = (volume : Measure (X → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  let μ (i : X) := (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (f i z))
  have hfin (i : X) : IsFiniteMeasure (μ i) := ⟨by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hi i) (Filter.Eventually.of_forall (hp i))]
    exact ENNReal.ofReal_lt_top⟩
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  have hi' : Integrable (fun x : X → ℝ => ∏ i, f i (x i)) (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) := Integrable.fintype_prod (f := f) fun i => (hi i).restrict
  have he : (volume : Measure (X → ℝ)).restrict (Set.pi Set.univ s) = Measure.pi (fun i => (volume : Measure ℝ).restrict (s i)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hp i (x i)), integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal (hi i).restrict (Filter.Eventually.of_forall (hp i))]
  · exact fun i _ => integral_nonneg (hp i)

omit [DecidableEq X] in
private theorem standard_density : ∃ q : ℝ, 0 < q ∧
    (Measure.pi fun _ : X => gaussianReal 0 1) = (volume : Measure (X → ℝ)).withDensity (fun w => ENNReal.ofReal (q * Real.exp (-(w ⬝ᵥ w) / 2))) := by
  let b := (√(2 * Real.pi))⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨b ^ Fintype.card X, pow_pos hb _, ?_⟩
  have hg : (fun _ : X => gaussianReal 0 1) = fun _ => volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    funext fun _ => gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hg, pi_withDensity_real _ (fun _ => integrable_gaussianPDFReal _ _) (fun _ => gaussianPDFReal_nonneg _ _)]
  congr 1
  funext x
  congr 1
  have he (z : ℝ) : gaussianPDFReal 0 1 z = b * Real.exp (-(z ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    norm_num [b, mul_comm, div_eq_mul_inv]
  simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, dotProduct, ← Finset.sum_div, ← Finset.sum_neg_distrib, pow_two]

/-! ### The law -/

/-- The law `e^{-U}` is the Gaussian law with the mean `a` and the covariance `A⁻¹`. -/
private theorem gibbsMeasure_quadratic_eq {A : Matrix X X ℝ} (hA : A.PosDef) (a : X → ℝ) (c : ℝ)
    (hP : IsProbabilityMeasure (gibbsMeasure fun k => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c)) :
    gibbsMeasure (fun k => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c) = (multivariateGaussian (WithLp.toLp 2 a) A⁻¹).map WithLp.ofLp := by
  set R : Matrix X X ℝ := CFC.sqrt A⁻¹ with hR
  have hRR : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg
  have hRt : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).isHermitian
  have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
  have hRA : R * (R * A) = 1 := by rw [← Matrix.mul_assoc, hRR, Matrix.nonsing_inv_mul _ hAu]
  have hRAR : R * A * R = 1 := mul_eq_one_comm.1 hRA
  have hdet : R.det ≠ 0 := fun h => by
    have := congrArg Matrix.det hRA
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let T : (X → ℝ) → X → ℝ := fun w => a + R *ᵥ w
  have mT : Measurable T := (by fun_prop : Continuous T).measurable
  have hmap : (multivariateGaussian (WithLp.toLp 2 a) A⁻¹).map WithLp.ofLp = (Measure.pi fun _ : X => gaussianReal 0 1).map T := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  obtain ⟨q, hq, hstd⟩ := standard_density (X := X)
  have hquad (w : X → ℝ) : (T w - a) ⬝ᵥ (A *ᵥ (T w - a)) = w ⬝ᵥ w := by
    have e : T w - a = R *ᵥ w := by simp only [T, add_sub_cancel_left]
    rw [e, Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRt, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRAR, Matrix.one_mulVec]
  let G : (X → ℝ) → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-((k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c)))
  have mG : Measurable G := by
    simp only [G, Matrix.mulVec, dotProduct]
    fun_prop
  have hvol : (volume : Measure (X → ℝ)).map T = ENNReal.ofReal |R.det⁻¹| • volume := by
    have h1 : T = (fun k => a + k) ∘ Matrix.toLin' R := by
      funext w
      simp only [T, Function.comp_apply, Matrix.toLin'_apply]
    rw [h1, ← Measure.map_map (measurable_const_add a) (by exact (LinearMap.continuous_of_finiteDimensional _).measurable), Real.map_matrix_volume_pi_eq_smul_volume_pi hdet,
      Measure.map_smul _ (measurable_const_add a).aemeasurable, map_add_left_eq_self]
  have hdens : (fun w : X → ℝ => ENNReal.ofReal (q * Real.exp (-(w ⬝ᵥ w) / 2))) = fun w => ENNReal.ofReal (q * Real.exp c) * G (T w) := by
    funext w
    simp only [G]
    rw [hquad, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hconst : (Measure.pi fun _ : X => gaussianReal 0 1).map T =
      (ENNReal.ofReal (q * Real.exp c) * ENNReal.ofReal |R.det⁻¹|) • gibbsMeasure (fun k => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply mT hs, hstd, withDensity_apply _ (mT hs), hdens, lintegral_const_mul _ (show Measurable fun w => G (T w) from mG.comp mT), ← setLIntegral_map hs mG mT, hvol, Measure.restrict_smul,
      lintegral_smul_measure, Measure.smul_apply, gibbsMeasure, withDensity_apply _ hs, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : X => gaussianReal 0 1).map T) := (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).2 inferInstance
  have hone : ENNReal.ofReal (q * Real.exp c) * ENNReal.ofReal |R.det⁻¹| = 1 := by
    have h := hprob.measure_univ
    rwa [hconst, Measure.smul_apply, hP.measure_univ, smul_eq_mul, mul_one] at h
  rw [hmap, hconst, hone, one_smul]

/-- The law `e^{-U}` with a quadratic energy is Gaussian, with the mean `a` and the covariance `A⁻¹`. -/
theorem gibbsMeasure_quadratic {A : Matrix X X ℝ} (hA : A.PosDef) (a : X → ℝ) (c : ℝ)
    (hP : IsProbabilityMeasure (gibbsMeasure fun k => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c)) :
    IsGaussian (gibbsMeasure fun k => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c) ∧
      (∀ x, ∫ k, k x ∂gibbsMeasure (fun k => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c) = a x) ∧
      ∀ x y, cov[fun k => k x, fun k => k y; gibbsMeasure (fun k => (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + c)] = A⁻¹ x y := by
  rw [gibbsMeasure_quadratic_eq hA a c hP]
  have mL : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) := by fun_prop
  refine ⟨inferInstanceAs (IsGaussian ((multivariateGaussian (WithLp.toLp 2 a) A⁻¹).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : X => ℝ)))), fun x => ?_, fun x y => ?_⟩
  · rw [integral_map mL.aemeasurable (measurable_pi_apply x).aestronglyMeasurable]
    have h := (EuclideanSpace.proj x : EuclideanSpace ℝ X →L[ℝ] ℝ).integral_comp_comm (μ := multivariateGaussian (WithLp.toLp 2 a) A⁻¹) (φ := fun k => k) IsGaussian.integrable_fun_id
    rw [integral_id_multivariateGaussian] at h
    exact h
  · rw [covariance_map_fun (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable mL.aemeasurable]
    exact covariance_eval_multivariateGaussian hA.inv.posSemidef x y

end Phi44Eps.Proofs.OrnsteinUhlenbeck
