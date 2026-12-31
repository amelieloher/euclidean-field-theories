module

public import Phi44Eps.Defs.S9.Chain
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The density of the centred Gaussian law

For a positive definite matrix `S` the law `centredGaussian S` has the density `gaussianDensity S 0`, with the constant `det(2πS)^{-1/2}` (paper `paper/phi44eps.tex`, e.obs.law,
line 6030). The law is the image of the standard one under `S^{1/2}`. The densities with different means differ by an exponential tilt (`gaussianDensity_shift`), which is the
square completed in Lemma 9.7(i).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.ObsEnergy

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem gaussianDensity_pos {S : Matrix X X ℝ} (hS : S.PosDef) (m k : X → ℝ) : 0 < gaussianDensity S m k := by
  have h : 0 < ((2 * Real.pi) • S).det := (hS.smul (by positivity : (0 : ℝ) < 2 * Real.pi)).det_pos
  unfold gaussianDensity
  positivity

@[fun_prop]
theorem continuous_gaussianDensity {Y : Type*} [TopologicalSpace Y] (S : Matrix X X ℝ) {m k : Y → X → ℝ} (hm : Continuous m) (hk : Continuous k) :
    Continuous fun y => gaussianDensity S (m y) (k y) := by
  unfold gaussianDensity
  fun_prop

/-- The square is completed: a shift of the mean by `Sφ` is a tilt by `exp(⟨k - m, φ⟩ - ½⟨φ, Sφ⟩)`. -/
theorem gaussianDensity_shift {S : Matrix X X ℝ} (hS : S.PosDef) (m k φ : X → ℝ) :
    gaussianDensity S (m + S *ᵥ φ) k = gaussianDensity S m k * Real.exp ((k - m) ⬝ᵥ φ - φ ⬝ᵥ (S *ᵥ φ) / 2) := by
  have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have ht : (S⁻¹)ᵀ = S⁻¹ := by simpa using hS.inv.isHermitian.eq
  have h1 : S⁻¹ *ᵥ (S *ᵥ φ) = φ := by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have h2 : (S *ᵥ φ) ⬝ᵥ (S⁻¹ *ᵥ (k - m)) = (k - m) ⬝ᵥ φ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, h1, dotProduct_comm]
  rw [gaussianDensity, gaussianDensity, mul_assoc, ← Real.exp_add]
  congr 2
  rw [show k - (m + S *ᵥ φ) = (k - m) - S *ᵥ φ by abel, mulVec_sub, h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, dotProduct_comm (S *ᵥ φ) φ]
  ring

omit [DecidableEq X] in
/-- (As in `Foundations/OrnsteinUhlenbeck/QuadraticLaw.lean`, where it is private.) -/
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
private theorem standard_density : (Measure.pi fun _ : X => gaussianReal 0 1) =
    (volume : Measure (X → ℝ)).withDensity (fun w => ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card X * Real.exp (-(w ⬝ᵥ w) / 2))) := by
  have hg : (fun _ : X => gaussianReal 0 1) = fun _ => volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    funext fun _ => gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hg, pi_withDensity_real _ (fun _ => integrable_gaussianPDFReal _ _) (fun _ => gaussianPDFReal_nonneg _ _)]
  congr 1
  funext x
  congr 1
  have he (z : ℝ) : gaussianPDFReal 0 1 z = (√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    norm_num [mul_comm, div_eq_mul_inv]
  simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, dotProduct, ← Finset.sum_div, ← Finset.sum_neg_distrib, pow_two]

/-- **The density of the centred Gaussian law**, for a positive definite covariance matrix. -/
theorem centredGaussian_eq_withDensity {S : Matrix X X ℝ} (hS : S.PosDef) :
    centredGaussian S = volume.withDensity fun k => ENNReal.ofReal (gaussianDensity S 0 k) := by
  set R : Matrix X X ℝ := CFC.sqrt S with hR
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have hRt : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hdd : R.det * R.det = S.det := by rw [← Matrix.det_mul, hRR]
  have hdet : R.det ≠ 0 := fun h => by
    rw [h, zero_mul] at hdd
    exact hS.det_pos.ne hdd
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr hdet
  let T : (X → ℝ) → X → ℝ := fun w => R *ᵥ w
  have mT : Measurable T := (by fun_prop : Continuous T).measurable
  have hmap : centredGaussian S = (Measure.pi fun _ : X => gaussianReal 0 1).map T := by
    rw [centredGaussian, multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext w
    simp only [Function.comp_apply, zero_add, ofLp_toEuclideanCLM, T, hR]
  have hquad (w : X → ℝ) : T w ⬝ᵥ (S⁻¹ *ᵥ T w) = w ⬝ᵥ w := by
    have h1 : S⁻¹ *ᵥ (R *ᵥ w) = R⁻¹ *ᵥ w := by
      rw [mulVec_mulVec, ← hRR, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul _ hRu, Matrix.mul_one]
    simp only [T]
    rw [h1, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, mul_nonsing_inv _ hRu, one_mulVec]
  have hconst : √((2 * Real.pi) • S).det = √(2 * Real.pi) ^ Fintype.card X * |R.det| := by
    rw [Matrix.det_smul, ← hdd, Real.sqrt_mul (by positivity), Real.sqrt_mul_self_eq_abs, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm (1 / 2 : ℝ)]
  let G : (X → ℝ) → ℝ≥0∞ := fun k => ENNReal.ofReal (gaussianDensity S 0 k)
  have mG : Measurable G := ENNReal.measurable_ofReal.comp (continuous_gaussianDensity S continuous_const continuous_id).measurable
  have hvol : (volume : Measure (X → ℝ)).map T = ENNReal.ofReal |R.det⁻¹| • volume := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have hdens : (fun w : X → ℝ => ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card X * Real.exp (-(w ⬝ᵥ w) / 2))) = fun w => ENNReal.ofReal |R.det| * G (T w) := by
    funext w
    simp only [G, gaussianDensity, sub_zero]
    rw [hquad, hconst, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have h0 : |R.det| ≠ 0 := abs_ne_zero.mpr hdet
    rw [mul_inv, inv_pow]
    field_simp
  refine Measure.ext fun s hs => ?_
  rw [hmap, Measure.map_apply mT hs, standard_density, withDensity_apply _ (mT hs), hdens, lintegral_const_mul _ (show Measurable fun w => G (T w) from mG.comp mT),
    ← setLIntegral_map hs mG mT, hvol, Measure.restrict_smul, lintegral_smul_measure, withDensity_apply _ hs, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hdet, abs_one, ENNReal.ofReal_one, one_mul]

/-- The law `centredGaussian S` is Gaussian. -/
theorem isGaussian_centredGaussian (S : Matrix X X ℝ) : IsGaussian (centredGaussian S) :=
  inferInstanceAs (IsGaussian ((multivariateGaussian 0 S).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : X => ℝ))))

end Phi44Eps.Proofs.ObsEnergy
