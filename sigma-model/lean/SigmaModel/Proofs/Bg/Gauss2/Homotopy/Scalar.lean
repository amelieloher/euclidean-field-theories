module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.AngleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# GaussianHomotopyScalar

The scalar-angle identity in place of the heat homotopy at L3906–3910
and L3933–3948.
-/

public section

open MeasureTheory Finset Matrix Set
open scoped Matrix

namespace SigmaModel.Bg
namespace Homotopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] noncomputable def angleMean (P : Matrix ι ι ℝ) (m z : ι → ℝ) (f : (ι → ℝ) → ℝ)
    (θ : ℝ) : ℝ :=
  ∫ ζ, f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P

@[expose] noncomputable def angleMoment (P : Matrix ι ι ℝ) (m z : ι → ℝ) (f : (ι → ℝ) → ℝ)
    (i : ι) (θ : ℝ) : ℝ :=
  ∫ ζ, ζ i * f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P

theorem angleMean_continuous (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) :
    Continuous (angleMean P m z f) := by
  change Continuous (fun θ => ∫ ζ, f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P)
  simpa only [one_mul] using
    (angle_avg_continuous P m z hf (w := fun _ _ => 1) continuous_const
      (B := 1) (k := 0) (by simp))

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateWeight_continuous (i : ι) :
    Continuous (Function.uncurry (fun (_ : ℝ) (ζ : ι → ℝ) => ζ i)) :=
  (continuous_apply i).comp continuous_snd

theorem angleMoment_continuous (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (i : ι) :
    Continuous (angleMoment P m z f i) :=
  angle_avg_continuous P m z hf (coordinateWeight_continuous i)
    (fun _ ζ => angle_coord_weight_bound i ζ)

theorem gaussianG0_eq_angleAverage (P : Matrix ι ι ℝ) (m : ι → ℝ)
    (f : (ι → ℝ) → ℝ) (i : ι) :
    (fun z => gaussianG0 P m f z i) = angleAverage P m (fun _ ζ => ζ i) f := by
  unfold gaussianG0 angleAverage
  rfl

omit [DecidableEq ι] in
private theorem angleVelocity_norm (m z ζ : ι → ℝ) (θ : ℝ) :
    ‖(-Real.sin θ) • (z - m) + Real.cos θ • ζ‖ ≤ (1 + ‖z - m‖) * (1 + ‖ζ‖) := by
  have h := norm_add_le ((-Real.sin θ) • (z - m)) (Real.cos θ • ζ)
  simp only [norm_smul, norm_neg, Real.norm_eq_abs] at h
  have hs := mul_le_of_le_one_left (norm_nonneg (z - m)) (Real.abs_sin_le_one θ)
  have hc := mul_le_of_le_one_left (norm_nonneg ζ) (Real.abs_cos_le_one θ)
  nlinarith [mul_nonneg (norm_nonneg (z - m)) (norm_nonneg ζ)]

private theorem fderiv_as_coordinate_sum {f : (ι → ℝ) → ℝ} (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i, v i * coordDeriv i f x := by
  have hv : ∑ i, v i • (Pi.single i 1 : ι → ℝ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [← hv]
  simp [coordDeriv, smul_eq_mul]

private theorem angleMean_hasDerivAt_integral (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (θ : ℝ) :
    HasDerivAt (angleMean P m z f)
      (∫ ζ, fderiv ℝ f (gaussianAngle m z ζ θ)
        ((-Real.sin θ) • (z - m) + Real.cos θ • ζ) ∂gaussianCoords 0 P) θ := by
  obtain ⟨A, k, hA, hf'⟩ := hf.2 1
  simp only [norm_iteratedFDeriv_one] at hf'
  have hc : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun t ζ => f (gaussianAngle m z ζ t))
    (F' := fun t ζ => fderiv ℝ f (gaussianAngle m z ζ t)
      ((-Real.sin t) • (z - m) + Real.cos t • ζ))
    (bound := fun ζ => (A * (1 + 2 * ‖m‖) ^ k * (1 + ‖z‖) ^ k * (1 + ‖z - m‖)) *
      (1 + ‖ζ‖) ^ (k + 1))
    Filter.univ_mem (Filter.Eventually.of_forall fun t => ?_)
    (jets_integrable (jets_angle_noise hf m z θ) 0 P)
    (by
      have ha : Continuous (fun ζ => gaussianAngle m z ζ θ) :=
        (angle_joint_continuous m z).comp (continuous_const.prodMk continuous_id)
      exact ((hc.comp ha).clm_apply (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun ζ t _ => ?_) ((gaussian_power_integrable 0 P _).const_mul _)
    (ae_of_all _ fun ζ t _ => ?_)).2
  · exact (jets_angle_noise hf m z t).1.continuous.aestronglyMeasurable
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc
      _ ≤ (A * (1 + 2 * ‖m‖) ^ k * (1 + ‖z‖) ^ k * (1 + ‖ζ‖) ^ k) *
          ((1 + ‖z - m‖) * (1 + ‖ζ‖)) :=
        mul_le_mul (angle_norm_growth hA hf' m z ζ t) (angleVelocity_norm m z ζ t)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  · exact (hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (angle_hasDerivAt m z ζ t)

@[expose] noncomputable def angleMeanSlope (P : Matrix ι ι ℝ) (m z : ι → ℝ) (f : (ι → ℝ) → ℝ)
    (θ : ℝ) : ℝ :=
  ∑ i, (Real.cos θ * angleMoment P m z (coordDeriv i f) i θ -
    Real.sin θ * (z i - m i) * angleMean P m z (coordDeriv i f) θ)

theorem angleMean_hasDerivAt (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (θ : ℝ) :
    HasDerivAt (angleMean P m z f) (angleMeanSlope P m z f θ) θ := by
  convert angleMean_hasDerivAt_integral P m z hf θ using 1
  have hi (i : ι) := jets_integrable (jets_angle_noise (jets_coordDeriv hf i) m z θ) 0 P
  have hj (i : ι) := angle_avg_integrable P m z (jets_coordDeriv hf i)
    (coordinateWeight_continuous i) (fun _ ζ => angle_coord_weight_bound i ζ) θ
  unfold angleMeanSlope angleMean angleMoment
  simp_rw [fderiv_as_coordinate_sum, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · refine sum_congr rfl fun i _ => ?_
    simp_rw [add_mul, mul_assoc]
    rw [integral_add (((hi i).const_mul (z i - m i)).const_mul (-Real.sin θ))
      ((hj i).const_mul (Real.cos θ))]
    simp only [integral_const_mul]
    ring
  · simp_rw [add_mul, mul_assoc]
    exact (((hi i).const_mul (z i - m i)).const_mul (-Real.sin θ)).add
      ((hj i).const_mul (Real.cos θ))

theorem angleMeanSlope_continuous (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) :
    Continuous (angleMeanSlope P m z f) := by
  unfold angleMeanSlope
  exact continuous_finsetSum _ fun i _ =>
    (Real.continuous_cos.mul (angleMoment_continuous P m z (jets_coordDeriv hf i) i)).sub
      ((Real.continuous_sin.mul continuous_const).mul
        (angleMean_continuous P m z (jets_coordDeriv hf i)))

theorem angleMean_zero (P : Matrix ι ι ℝ) (m z : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    angleMean P m z f 0 = f z := by
  simp [angleMean, angle_eq]

theorem angleMean_pi_div_two (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) :
    angleMean P m z f (Real.pi / 2) = ∫ x, f x ∂gaussianCoords m P := by
  simp only [angleMean, angle_eq, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
    one_smul, add_zero]
  rw [← gaussian_coords_translate m P]
  exact (integral_map (by fun_prop) hf.1.continuous.aestronglyMeasurable).symm


theorem score_dot_covariance {P : Matrix ι ι ℝ} (hP : P.PosDef) (m z : ι → ℝ) (j : ι) :
    (∑ i, gaussianScore m P z i * P i j) = z j - m j := by
  have h : gaussianScore m P z = gaussianScore 0 P (z - m) := by simp [gaussianScore]
  have hsym (i : ι) : P i j = P j i := by
    simpa only [star_trivial] using hP.isHermitian.apply j i
  simp_rw [hsym, mul_comm (gaussianScore m P z _) (P j _)]
  change (P *ᵥ gaussianScore m P z) j = _
  rw [h, mulVec_centered_score hP]
  rfl

theorem sum_score_angleMoment {P : Matrix ι ι ℝ} (hP : P.PosDef) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (θ : ℝ) :
    (∑ i, gaussianScore m P z i * angleMoment P m z f i θ) =
      ∑ j, Real.sin θ * (z j - m j) * angleMean P m z (coordDeriv j f) θ := by
  have he (i : ι) := (GaussianAngleDerivative.proof P m z f hP hf i).2 θ |>.2.2
  change ∑ i, gaussianScore m P z i * (∫ ζ, ζ i * f (gaussianAngle m z ζ θ)
    ∂gaussianCoords 0 P) = _
  simp_rw [he, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h (i : ι) :
      gaussianScore m P z i * (Real.sin θ *
        (P i j * angleMean P m z (coordDeriv j f) θ)) =
      Real.sin θ * (gaussianScore m P z i * P i j) *
        angleMean P m z (coordDeriv j f) θ := by ring
  change ∑ i, gaussianScore m P z i * (Real.sin θ *
    (P i j * angleMean P m z (coordDeriv j f) θ)) = _
  simp_rw [h, ← sum_mul, ← mul_sum, score_dot_covariance hP]

theorem jets_gaussianG0 (P : Matrix ι ι ℝ) (m : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (i : ι) :
    HasPolynomialJets (fun z => gaussianG0 P m f z i) := by
  rw [gaussianG0_eq_angleAverage]
  exact jets_angleAverage P m hf (coordinateWeight_continuous i)
    (fun _ ζ => angle_coord_weight_bound i ζ)

private theorem div_gaussianG0_eq (P : Matrix ι ι ℝ) (hP : P.PosDef) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) :
    coordDiv (gaussianScore m P) (gaussianG0 P m f) z =
      ∫ θ in Ioc 0 (Real.pi / 2), -angleMeanSlope P m z f θ := by
  have hd (i : ι) := coordDeriv_angleAverage P m z hf (coordinateWeight_continuous i)
    (fun _ ζ => angle_coord_weight_bound i ζ) i
  have hc (i : ι) := angleMoment_continuous P m z hf i
  have hd' (i : ι) := (angleMoment_continuous P m z (jets_coordDeriv hf i) i)
  have he (i : ι) :
      gaussianScore m P z i * gaussianG0 P m f z i -
          coordDeriv i (fun x => gaussianG0 P m f x i) z =
        ∫ θ in Ioc 0 (Real.pi / 2), (gaussianScore m P z i * angleMoment P m z f i θ -
          Real.cos θ * angleMoment P m z (coordDeriv i f) i θ) := by
    have hsub : IntegrableOn (fun θ => Real.cos θ * angleMoment P m z
        (coordDeriv i f) i θ) (Ioc 0 (Real.pi / 2)) :=
      (Real.continuous_cos.mul (hd' i)).integrableOn_Ioc
    rw [gaussianG0_eq_angleAverage, hd, integral_sub
      ((hc i).integrableOn_Ioc.const_mul (gaussianScore m P z i)) hsub, integral_const_mul]
    unfold gaussianG0 angleAverage angleMoment
    congr 1
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ζ => by ring)
  rw [coordDiv]
  simp_rw [he]
  have hi (i : ι) : IntegrableOn (fun θ =>
      gaussianScore m P z i * angleMoment P m z f i θ -
        Real.cos θ * angleMoment P m z (coordDeriv i f) i θ) (Ioc 0 (Real.pi / 2)) :=
    (((hc i).const_mul _).sub (Real.continuous_cos.mul (hd' i))).integrableOn_Ioc
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  simp only [sum_sub_distrib, sum_score_angleMoment hP m z hf θ, angleMeanSlope]
  ring

end Homotopy

open Homotopy in
theorem GaussianHomotopyScalar.proof : GaussianHomotopyScalar.Stmt := by
  intro ι _ _ P m f hP hf
  refine ⟨jets_integrable hf m P, jets_gaussianG0 P m hf, fun z => ?_⟩
  rw [div_gaussianG0_eq P hP m z hf, integral_neg]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
    (fun θ _ => angleMean_hasDerivAt P m z hf θ)
    ((angleMeanSlope_continuous P m z hf).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by positivity), angleMean_zero,
    angleMean_pi_div_two P m z hf] at h
  rw [h]
  ring

end SigmaModel.Bg
