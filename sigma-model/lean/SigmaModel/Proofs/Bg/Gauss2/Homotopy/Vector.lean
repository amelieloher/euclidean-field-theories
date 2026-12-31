module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar

/-!
# GaussianHomotopyVector

The scalar-angle identity in degree one at L3902 and L3933–3948.
-/

public section

open MeasureTheory Finset Matrix Set
open scoped Matrix

namespace SigmaModel.Bg
namespace Homotopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem jets_coordDiv_score (P : Matrix ι ι ℝ) (m : ι → ℝ) {F : (ι → ℝ) → ι → ℝ}
    (hf : ∀ i, HasPolynomialJets (fun x => F x i)) :
    HasPolynomialJets (coordDiv (gaussianScore m P) F) := by
  let g (i : ι) (x : ι → ℝ) :=
    gaussianScore m P x i * F x i - coordDeriv i (fun y => F y i) x
  have h : coordDiv (gaussianScore m P) F = ∑ i, g i :=
    funext fun x => (Finset.sum_apply x univ g).symm
  rw [h]
  exact jets_sum univ fun i _ =>
    jets_sub (jets_mul (jets_score P m i) (hf i)) (jets_coordDeriv (hf i) i)

omit [Fintype ι] [DecidableEq ι] in
private theorem crossWeight_continuous (i : ι) :
    Continuous (Function.uncurry (fun (θ : ℝ) (ζ : ι → ℝ) => Real.cos θ * ζ i)) :=
  (Real.continuous_cos.comp continuous_fst).mul (coordinateWeight_continuous i)

omit [DecidableEq ι] in
private theorem crossWeight_bound (i : ι) (θ : ℝ) (ζ : ι → ℝ) :
    ‖Real.cos θ * ζ i‖ ≤ 1 * (1 + ‖ζ‖) ^ (1 : ℕ) := by
  rw [norm_mul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
    (angle_coord_weight_bound i ζ)

private theorem angleAverage_cos_eq (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    (f : (ι → ℝ) → ℝ) (i : ι) (k : ℕ) :
    angleAverage P m (fun θ ζ => Real.cos θ ^ k * ζ i) f z =
      ∫ θ in Ioc 0 (Real.pi / 2), Real.cos θ ^ k * angleMoment P m z f i θ := by
  unfold angleAverage angleMoment
  simp_rw [mul_assoc, integral_const_mul]

private theorem gaussianG1_eq (P : Matrix ι ι ℝ) (m : ι → ℝ) {F : (ι → ℝ) → ι → ℝ}
    (hf : ∀ i, HasPolynomialJets (fun x => F x i)) (i j : ι) :
    (fun z => gaussianG1 P m F z i j) =
      angleAverage P m (fun θ ζ => Real.cos θ * ζ i) (fun x => F x j) -
      angleAverage P m (fun θ ζ => Real.cos θ * ζ j) (fun x => F x i) := by
  funext z
  have h (i j : ι) θ := angle_avg_integrable P m z (hf j) (coordinateWeight_continuous i)
    (fun _ ζ => angle_coord_weight_bound i ζ) θ
  have hc (i j : ι) := Real.continuous_cos.mul (angleMoment_continuous P m z (hf j) i)
  change gaussianG1 P m F z i j = angleAverage P m _ _ z - angleAverage P m _ _ z
  simp_rw [show (fun (θ : ℝ) (ζ : ι → ℝ) => Real.cos θ * ζ i) =
    (fun θ ζ => Real.cos θ ^ (1 : ℕ) * ζ i) from by simp,
    show (fun (θ : ℝ) (ζ : ι → ℝ) => Real.cos θ * ζ j) =
    (fun θ ζ => Real.cos θ ^ (1 : ℕ) * ζ j) from by simp,
    angleAverage_cos_eq, pow_one]
  unfold gaussianG1 wedgeCoeffs angleMoment
  simp_rw [integral_sub (h i j _) (h j i _), mul_sub]
  exact integral_sub (hc i j).integrableOn_Ioc (hc j i).integrableOn_Ioc

private theorem coordDeriv_sub {f g : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (hg : HasPolynomialJets g) (i : ι) (z : ι → ℝ) :
    coordDeriv i (f - g) z = coordDeriv i f z - coordDeriv i g z := by
  rw [coordDeriv, fderiv_sub (hf.1.differentiable (by simp) z) (hg.1.differentiable (by simp) z)]
  rfl

private theorem gaussianScore_angle (P : Matrix ι ι ℝ) (m z ζ : ι → ℝ) (θ : ℝ) :
    gaussianScore m P (gaussianAngle m z ζ θ) =
      Real.cos θ • gaussianScore m P z + Real.sin θ • gaussianScore 0 P ζ := by
  have h : gaussianAngle m z ζ θ - m = Real.cos θ • (z - m) + Real.sin θ • ζ := by
    rw [angle_eq]
    abel
  simp only [gaussianScore, h, sub_zero, mulVec_add, mulVec_smul]

private theorem ibp_coordinate_times (P : Matrix ι ι ℝ) (hP : P.PosDef) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (i j : ι) (θ : ℝ) :
    (∫ ζ, gaussianScore 0 P ζ i * (ζ j * f (gaussianAngle m z ζ θ)) ∂gaussianCoords 0 P) =
      (if i = j then angleMean P m z f θ else 0) +
        Real.sin θ * angleMoment P m z (coordDeriv i f) j θ := by
  let g := fun ζ => f (gaussianAngle m z ζ θ)
  have hg : HasPolynomialJets g := jets_angle_noise hf m z θ
  have he (ζ : ι → ℝ) : coordDeriv i ((fun x => x j) * g) ζ =
      (if i = j then g ζ else 0) + Real.sin θ * (ζ j * coordDeriv i f (gaussianAngle m z ζ θ)) := by
    unfold coordDeriv
    have hdiff : DifferentiableAt ℝ (fun x : ι → ℝ => x j) ζ :=
      (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).differentiableAt
    rw [fderiv_mul hdiff (hg.1.differentiable (by simp) ζ)]
    have hproj : fderiv ℝ (fun x : ι → ℝ => x j) ζ = ContinuousLinearMap.proj j :=
      (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).fderiv
    rw [hproj]
    have hd := angle_noise_coordDeriv hf m z ζ θ i
    change fderiv ℝ g ζ (Pi.single i 1) = _ at hd
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hd]
    by_cases hij : i = j
    · subst j
      simp [Pi.single_eq_same, g, coordDeriv]
      ring
    · simp [hij, g, coordDeriv]
      ring
  change (∫ ζ, gaussianScore 0 P ζ i * ((fun x : ι → ℝ => x j) * g) ζ ∂gaussianCoords 0 P) = _
  rw [← gaussian_ibp_score hP (jets_mul (jets_proj j) hg), integral_congr_ae (ae_of_all _ he)]
  rw [integral_add (by
    by_cases hij : i = j
    · simpa only [ite_eq_left hij] using jets_integrable hg 0 P
    · simp only [ite_eq_right hij]; exact integrable_zero _ _ _)
    ((angle_avg_integrable P m z (jets_coordDeriv hf i) (coordinateWeight_continuous j)
      (fun _ ζ => angle_coord_weight_bound j ζ) θ).const_mul _), integral_const_mul]
  split_ifs <;> simp [angleMean, angleMoment, g]


private theorem angleMoment_div_summand (P : Matrix ι ι ℝ) (hP : P.PosDef) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (i j : ι) (θ : ℝ) :
    angleMoment P m z (fun x => gaussianScore m P x i * f x - coordDeriv i f x) j θ =
      Real.cos θ * gaussianScore m P z i * angleMoment P m z f j θ -
        Real.cos θ ^ 2 * angleMoment P m z (coordDeriv i f) j θ +
        Real.sin θ * (if i = j then angleMean P m z f θ else 0) := by
  let g := fun ζ => f (gaussianAngle m z ζ θ)
  let c := Real.cos θ
  let s := Real.sin θ
  let ν := gaussianCoords (0 : ι → ℝ) P
  let A := fun ζ => ζ j * g ζ
  let D := fun ζ => ζ j * coordDeriv i f (gaussianAngle m z ζ θ)
  let Q := fun ζ => gaussianScore 0 P ζ i * A ζ
  have hiA : Integrable A ν :=
    jets_integrable (jets_mul (jets_proj j) (jets_angle_noise hf m z θ)) 0 P
  have hiD : Integrable D ν :=
    jets_integrable (jets_mul (jets_proj j) (jets_angle_noise (jets_coordDeriv hf i) m z θ)) 0 P
  have hiQ : Integrable Q ν :=
    jets_integrable (jets_mul (jets_score P 0 i)
      (jets_mul (jets_proj j) (jets_angle_noise hf m z θ))) 0 P
  have he : angleMoment P m z (fun x => gaussianScore m P x i * f x - coordDeriv i f x) j θ =
      ∫ ζ, c * gaussianScore m P z i * A ζ + s * Q ζ - D ζ ∂ν := by
    unfold angleMoment
    apply integral_congr_ae
    refine ae_of_all _ fun ζ => ?_
    dsimp only
    rw [gaussianScore_angle]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, Q, D, g, c, s]
    ring
  have hA := hiA.const_mul (c * gaussianScore m P z i)
  have hQ := hiQ.const_mul s
  have hAQ : Integrable (fun ζ => c * gaussianScore m P z i * A ζ + s * Q ζ) ν := hA.add hQ
  rw [he, integral_sub hAQ hiD, integral_add hA hQ]
  simp only [integral_const_mul]
  have hq : (∫ ζ, Q ζ ∂ν) = (if i = j then angleMean P m z f θ else 0) +
      s * angleMoment P m z (coordDeriv i f) j θ := ibp_coordinate_times P hP m z hf i j θ
  rw [hq]
  change c * gaussianScore m P z i * angleMoment P m z f j θ +
      s * ((if i = j then angleMean P m z f θ else 0) +
      s * angleMoment P m z (coordDeriv i f) j θ) -
      angleMoment P m z (coordDeriv i f) j θ = _
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  change _ = c * gaussianScore m P z i * angleMoment P m z f j θ -
    c ^ 2 * angleMoment P m z (coordDeriv i f) j θ +
    s * (if i = j then angleMean P m z f θ else 0)
  linear_combination (angleMoment P m z (coordDeriv i f) j θ) * hcs

private theorem angleMoment_coordDiv (P : Matrix ι ι ℝ) (hP : P.PosDef) (m z : ι → ℝ)
    {F : (ι → ℝ) → ι → ℝ} (hf : ∀ i, HasPolynomialJets (fun x => F x i))
    (j : ι) (θ : ℝ) :
    angleMoment P m z (coordDiv (gaussianScore m P) F) j θ =
      (∑ i, (Real.cos θ * gaussianScore m P z i * angleMoment P m z (fun x => F x i) j θ -
        Real.cos θ ^ 2 * angleMoment P m z (coordDeriv i (fun x => F x i)) j θ)) +
      Real.sin θ * angleMean P m z (fun x => F x j) θ := by
  let g (i : ι) (x : ι → ℝ) :=
    gaussianScore m P x i * F x i - coordDeriv i (fun y => F y i) x
  have hg (i : ι) : HasPolynomialJets (g i) :=
    jets_sub (jets_mul (jets_score P m i) (hf i)) (jets_coordDeriv (hf i) i)
  have he : angleMoment P m z (coordDiv (gaussianScore m P) F) j θ =
      ∑ i, angleMoment P m z (g i) j θ := by
    simp only [angleMoment, coordDiv, mul_sum]
    exact integral_finsetSum _ fun i _ => angle_avg_integrable P m z (hg i)
      (coordinateWeight_continuous j) (fun _ ζ => angle_coord_weight_bound j ζ) θ
  rw [he]
  simp_rw [show ∀ i, angleMoment P m z (g i) j θ = _ from
    fun i => angleMoment_div_summand P hP m z (hf i) i j θ, sum_add_distrib, ← mul_sum]
  simp

private theorem gaussianG1_point_coordDeriv (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {F : (ι → ℝ) → ι → ℝ} (hf : ∀ i, HasPolynomialJets (fun x => F x i)) (i j k : ι) :
    coordDeriv k (fun y => gaussianG1 P m F y i j) z =
      angleAverage P m (fun θ ζ => Real.cos θ ^ 2 * ζ i) (coordDeriv k (fun x => F x j)) z -
      angleAverage P m (fun θ ζ => Real.cos θ ^ 2 * ζ j) (coordDeriv k (fun x => F x i)) z := by
  have hj (i j : ι) := jets_angleAverage P m (hf j) (crossWeight_continuous i)
    (crossWeight_bound i)
  rw [gaussianG1_eq P m hf i j, coordDeriv_sub (hj i j) (hj j i)]
  rw [coordDeriv_angleAverage P m z (hf j) (crossWeight_continuous i) (crossWeight_bound i),
    coordDeriv_angleAverage P m z (hf i) (crossWeight_continuous j) (crossWeight_bound j)]
  have h (l : ι) : (fun θ (ζ : ι → ℝ) => (Real.cos θ * ζ l) * Real.cos θ) =
      (fun θ ζ => Real.cos θ ^ 2 * ζ l) := by
    funext θ ζ
    ring
  rw [h, h]

private noncomputable def angleDivSummand (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    (F : (ι → ℝ) → ι → ℝ) (i j : ι) (θ : ℝ) : ℝ :=
  gaussianScore m P z i * (Real.cos θ * angleMoment P m z (fun x => F x j) i θ -
    Real.cos θ * angleMoment P m z (fun x => F x i) j θ) -
    (Real.cos θ ^ 2 * angleMoment P m z (coordDeriv i (fun x => F x j)) i θ -
      Real.cos θ ^ 2 * angleMoment P m z (coordDeriv i (fun x => F x i)) j θ)

private theorem angleDivSummand_integrable (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {F : (ι → ℝ) → ι → ℝ} (hf : ∀ i, HasPolynomialJets (fun x => F x i)) (i j : ι) :
    IntegrableOn (angleDivSummand P m z F i j) (Ioc 0 (Real.pi / 2)) := by
  have hc : Continuous (angleDivSummand P m z F i j) :=
    (((Real.continuous_cos.mul (angleMoment_continuous P m z (hf j) i)).sub
      (Real.continuous_cos.mul (angleMoment_continuous P m z (hf i) j))).const_mul _).sub
      (((Real.continuous_cos.pow 2).mul
        (angleMoment_continuous P m z (jets_coordDeriv (hf j) i) i)).sub
        ((Real.continuous_cos.pow 2).mul
          (angleMoment_continuous P m z (jets_coordDeriv (hf i) i) j)))
  exact hc.integrableOn_Ioc

private theorem gaussianG1_div_eq (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {F : (ι → ℝ) → ι → ℝ} (hf : ∀ i, HasPolynomialJets (fun x => F x i)) (j : ι) :
    coordDivTwo (gaussianScore m P) (gaussianG1 P m F) z j =
      ∫ θ in Ioc 0 (Real.pi / 2), ∑ i, angleDivSummand P m z F i j θ := by
  have hint (f : (ι → ℝ) → ℝ) (h : HasPolynomialJets f) (i : ι) (n : ℕ) :
      IntegrableOn (fun θ => Real.cos θ ^ n * angleMoment P m z f i θ)
        (Ioc 0 (Real.pi / 2)) :=
    ((Real.continuous_cos.pow n).mul (angleMoment_continuous P m z h i)).integrableOn_Ioc
  have he (i : ι) :
      gaussianScore m P z i * gaussianG1 P m F z i j -
        coordDeriv i (fun y => gaussianG1 P m F y i j) z =
      ∫ θ in Ioc 0 (Real.pi / 2), angleDivSummand P m z F i j θ := by
    have hg := congrFun (gaussianG1_eq P m hf i j) z
    change gaussianG1 P m F z i j =
      angleAverage P m (fun θ ζ => Real.cos θ * ζ i) (fun x => F x j) z -
      angleAverage P m (fun θ ζ => Real.cos θ * ζ j) (fun x => F x i) z at hg
    rw [hg, gaussianG1_point_coordDeriv P m z hf i j i]
    have hc (l : ι) : (fun (θ : ℝ) (ζ : ι → ℝ) => Real.cos θ * ζ l) =
        (fun θ ζ => Real.cos θ ^ (1 : ℕ) * ζ l) := by simp
    simp_rw [hc, angleAverage_cos_eq]
    unfold angleDivSummand
    simp only [pow_one]
    have hi₁ : IntegrableOn (fun θ => Real.cos θ * angleMoment P m z (fun x => F x j) i θ)
        (Ioc 0 (Real.pi / 2)) := by simpa only [pow_one] using hint _ (hf j) i 1
    have hi₂ : IntegrableOn (fun θ => Real.cos θ * angleMoment P m z (fun x => F x i) j θ)
        (Ioc 0 (Real.pi / 2)) := by simpa only [pow_one] using hint _ (hf i) j 1
    have hi₃ := hint _ (jets_coordDeriv (hf j) i) i 2
    have hi₄ := hint _ (jets_coordDeriv (hf i) i) j 2
    have hleft : IntegrableOn (fun θ => gaussianScore m P z i *
        (Real.cos θ * angleMoment P m z (fun x => F x j) i θ -
          Real.cos θ * angleMoment P m z (fun x => F x i) j θ)) (Ioc 0 (Real.pi / 2)) :=
      (hi₁.sub hi₂).const_mul _
    have hright : IntegrableOn (fun θ =>
        Real.cos θ ^ 2 * angleMoment P m z (coordDeriv i (fun x => F x j)) i θ -
          Real.cos θ ^ 2 * angleMoment P m z (coordDeriv i (fun x => F x i)) j θ)
        (Ioc 0 (Real.pi / 2)) := hi₃.sub hi₄
    rw [integral_sub hleft hright, integral_const_mul, integral_sub hi₁ hi₂,
      integral_sub hi₃ hi₄]
  unfold coordDivTwo coordDiv
  simp_rw [he]
  exact (integral_finsetSum _ fun i _ => angleDivSummand_integrable P m z hf i j).symm

private theorem angle_vector_identity {P : Matrix ι ι ℝ} (hP : P.PosDef) (m z : ι → ℝ)
    {F : (ι → ℝ) → ι → ℝ} (hf : ∀ i, HasPolynomialJets (fun x => F x i))
    (j : ι) (θ : ℝ) :
    (∑ i, angleDivSummand P m z F i j θ) +
      angleMoment P m z (coordDiv (gaussianScore m P) F) j θ =
      -Real.cos θ * angleMeanSlope P m z (fun x => F x j) θ +
        Real.sin θ * angleMean P m z (fun x => F x j) θ := by
  rw [angleMoment_coordDiv P hP m z hf j θ]
  unfold angleDivSummand angleMeanSlope
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc]
  have he : (∑ i, gaussianScore m P z i * Real.cos θ *
      angleMoment P m z (fun x => F x j) i θ) =
      Real.cos θ * ∑ i, Real.sin θ * (z i - m i) *
        angleMean P m z (coordDeriv i (fun x => F x j)) θ := by
    rw [← sum_score_angleMoment hP m z (hf j) θ, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  simp_rw [mul_comm (Real.cos θ) (gaussianScore m P z _)]
  simp only [mul_sum]
  simp_rw [← mul_assoc, neg_mul, sum_neg_distrib]
  ring

end Homotopy

open Homotopy in
theorem GaussianHomotopyVector.proof : GaussianHomotopyVector.Stmt := by
  intro ι _ _ P m F hP hf s
  have hdiv := jets_coordDiv_score P m hf
  refine ⟨hdiv, fun i j => ?_, fun z j => ?_⟩
  · rw [gaussianG1_eq P m hf i j]
    exact jets_sub (jets_angleAverage P m (hf j) (crossWeight_continuous i)
      (crossWeight_bound i)) (jets_angleAverage P m (hf i) (crossWeight_continuous j)
      (crossWeight_bound j))
  · change coordDivTwo (gaussianScore m P) (gaussianG1 P m F) z j +
      gaussianG0 P m (coordDiv (gaussianScore m P) F) z j = _
    rw [gaussianG1_div_eq P m z hf j]
    change (∫ θ in Ioc 0 (Real.pi / 2), ∑ i, angleDivSummand P m z F i j θ) +
      (∫ θ in Ioc 0 (Real.pi / 2), angleMoment P m z
        (coordDiv (gaussianScore m P) F) j θ) = F z j
    rw [← integral_add (integrable_finsetSum _ fun i _ => angleDivSummand_integrable P m z hf i j)
      (angleMoment_continuous P m z hdiv j).integrableOn_Ioc]
    simp_rw [angle_vector_identity hP m z hf j]
    let H := fun θ => Real.cos θ * angleMean P m z (fun x => F x j) θ
    have hd θ : HasDerivAt H
        (-( -Real.cos θ * angleMeanSlope P m z (fun x => F x j) θ +
          Real.sin θ * angleMean P m z (fun x => F x j) θ)) θ := by
      convert (Real.hasDerivAt_cos θ).mul (angleMean_hasDerivAt P m z (hf j) θ) using 1
      ring
    have hc : Continuous (fun θ =>
        -( -Real.cos θ * angleMeanSlope P m z (fun x => F x j) θ +
          Real.sin θ * angleMean P m z (fun x => F x j) θ)) :=
      ((Real.continuous_cos.neg.mul (angleMeanSlope_continuous P m z (hf j))).add
        (Real.continuous_sin.mul (angleMean_continuous P m z (hf j)))).neg
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
      (fun θ _ => hd θ) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by positivity), integral_neg] at h
    simp only [H, Real.cos_pi_div_two, zero_mul, Real.cos_zero, one_mul, angleMean_zero,
      zero_sub] at h
    exact neg_injective h

end SigmaModel.Bg
