module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
public import SigmaModel.Proofs.Bg.Gauss.Measure.IBP
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# GaussianAngleDerivative

Integration by parts for the scalar-angle interpolation (L3906–3910, L3958,
L4042), and bounds for its Gaussian integrands.
-/

public section

open MeasureTheory Finset Matrix
open scoped Matrix

namespace SigmaModel.Bg
namespace Homotopy

variable {ι : Type*}

theorem angle_eq (m z ζ : ι → ℝ) (θ : ℝ) :
    gaussianAngle m z ζ θ = m + Real.cos θ • (z - m) + Real.sin θ • ζ := rfl

variable [Fintype ι]

theorem angle_norm_bound (m z ζ : ι → ℝ) (θ : ℝ) :
    1 + ‖gaussianAngle m z ζ θ‖ ≤ (1 + 2 * ‖m‖) * (1 + ‖z‖) * (1 + ‖ζ‖) := by
  rw [angle_eq]
  have hc : ‖Real.cos θ • (z - m)‖ ≤ ‖z‖ + ‖m‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)).trans (norm_sub_le _ _)
  have hs : ‖Real.sin θ • ζ‖ ≤ ‖ζ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)
  have h := (norm_add_le (m + Real.cos θ • (z - m)) (Real.sin θ • ζ)).trans
    (add_le_add ((norm_add_le m _).trans (add_le_add_right hc _)) hs)
  have hmz := mul_nonneg (norm_nonneg m) (norm_nonneg z)
  have hmζ := mul_nonneg (norm_nonneg m) (norm_nonneg ζ)
  have hzζ := mul_nonneg (norm_nonneg z) (norm_nonneg ζ)
  have hmzζ := mul_nonneg hmz (norm_nonneg ζ)
  nlinarith

omit [Fintype ι] in
theorem angle_continuous : Continuous (fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × ℝ =>
    gaussianAngle p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [angle_eq]
  fun_prop

theorem angle_hasFDerivAt_noise (m z ζ : ι → ℝ) (θ : ℝ) :
    HasFDerivAt (fun x => gaussianAngle m z x θ)
      (Real.sin θ • ContinuousLinearMap.id ℝ (ι → ℝ)) ζ := by
  simp only [angle_eq]
  exact ((hasFDerivAt_id ζ).const_smul (Real.sin θ)).const_add _

theorem angle_hasDerivAt (m z ζ : ι → ℝ) (θ : ℝ) :
    HasDerivAt (gaussianAngle m z ζ) ((-Real.sin θ) • (z - m) + Real.cos θ • ζ) θ := by
  change HasDerivAt (fun t => m + Real.cos t • (z - m) + Real.sin t • ζ) _ θ
  exact (((Real.hasDerivAt_cos θ).smul_const (z - m)).const_add m).add
    ((Real.hasDerivAt_sin θ).smul_const ζ)

theorem angle_norm_growth {G : Type*} [NormedAddCommGroup G]
    {f : (ι → ℝ) → G} {A : ℝ} {k : ℕ} (hA : 0 ≤ A)
    (hf : ∀ x, ‖f x‖ ≤ A * (1 + ‖x‖) ^ k) (m z ζ : ι → ℝ) (θ : ℝ) :
    ‖f (gaussianAngle m z ζ θ)‖ ≤
      A * (1 + 2 * ‖m‖) ^ k * (1 + ‖z‖) ^ k * (1 + ‖ζ‖) ^ k := by
  refine (hf _).trans ?_
  rw [mul_assoc A, mul_assoc A, ← mul_pow, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (angle_norm_bound m z ζ θ) k) hA

omit [Fintype ι] in
theorem angle_joint_continuous (m z : ι → ℝ) :
    Continuous (fun p : ℝ × (ι → ℝ) => gaussianAngle m z p.2 p.1) :=
  angle_continuous.comp (f := fun p : ℝ × (ι → ℝ) => (m, z, p.2, p.1)) (by fun_prop)

theorem angle_weight_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : (ι → ℝ) → G} {A : ℝ} {r : ℕ} (hA : 0 ≤ A)
    (hf : ∀ x, ‖f x‖ ≤ A * (1 + ‖x‖) ^ r)
    {w : ℝ → (ι → ℝ) → ℝ} {B : ℝ} {k : ℕ}
    (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ B * (1 + ‖ζ‖) ^ k) (m z ζ : ι → ℝ) (θ : ℝ) :
    ‖w θ ζ • f (gaussianAngle m z ζ θ)‖ ≤
      B * (A * (1 + 2 * ‖m‖) ^ r) * (1 + ‖z‖) ^ r * (1 + ‖ζ‖) ^ (k + r) := by
  rw [norm_smul]
  refine (mul_le_mul (hw θ ζ) (angle_norm_growth hA hf m z ζ θ)
    (norm_nonneg _) ((norm_nonneg _).trans (hw θ ζ))).trans_eq ?_
  rw [pow_add]
  ring

theorem angle_coord_weight_bound (i : ι) (ζ : ι → ℝ) :
    ‖ζ i‖ ≤ 1 * (1 + ‖ζ‖) ^ (1 : ℕ) := by
  simpa only [one_mul, pow_one] using
    (norm_le_pi_norm ζ i).trans (le_add_of_nonneg_left zero_le_one)

theorem angle_avg_continuous [DecidableEq ι] (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    {w : ℝ → (ι → ℝ) → ℝ} (hwc : Continuous (Function.uncurry w))
    {B : ℝ} {k : ℕ} (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ B * (1 + ‖ζ‖) ^ k) :
    Continuous (fun θ => ∫ ζ, w θ ζ * f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P) := by
  obtain ⟨A, r, hA, hfr⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hfr
  have hc : Continuous (fun p : ℝ × (ι → ℝ) => w p.1 p.2 *
      f (gaussianAngle m z p.2 p.1)) :=
    hwc.mul (hf.1.continuous.comp (angle_joint_continuous m z))
  exact continuous_of_dominated
    (fun θ => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun θ => ae_of_all _ (fun ζ => angle_weight_bound hA hfr hw m z ζ θ))
    ((gaussian_power_integrable 0 P (k + r)).const_mul
      (B * (A * (1 + 2 * ‖m‖) ^ r) * (1 + ‖z‖) ^ r))
    (ae_of_all _ fun ζ => hc.comp (continuous_id.prodMk continuous_const))

theorem angle_avg_integrable [DecidableEq ι] (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    {w : ℝ → (ι → ℝ) → ℝ} (hwc : Continuous (Function.uncurry w))
    {B : ℝ} {k : ℕ} (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ B * (1 + ‖ζ‖) ^ k) (θ : ℝ) :
    Integrable (fun ζ => w θ ζ * f (gaussianAngle m z ζ θ)) (gaussianCoords 0 P) := by
  obtain ⟨A, r, hA, hfr⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hfr
  have hc : Continuous (fun ζ => w θ ζ * f (gaussianAngle m z ζ θ)) :=
    (hwc.comp (continuous_const.prodMk continuous_id)).mul
      (hf.1.continuous.comp ((angle_joint_continuous m z).comp
        (continuous_const.prodMk continuous_id)))
  exact gaussian_integrable_of_growth hc 0 P (fun ζ => angle_weight_bound hA hfr hw m z ζ θ)

theorem iteratedFDeriv_affine {f : (ι → ℝ) → ℝ}
    (hf : HasPolynomialJets f) (r : ℕ) (a x : ι → ℝ) (c : ℝ) :
    iteratedFDeriv ℝ r (fun y => f (a + c • y)) x =
      c ^ r • iteratedFDeriv ℝ r f (a + c • x) := by
  let g := fun y => f (a + y)
  change iteratedFDeriv ℝ r (fun y => g (c • y)) x = _
  rw [iteratedFDeriv_comp_const_smul c (f := g) (by
    dsimp [g]
    exact (hf.1.of_le (by simp)).comp (contDiff_const.add contDiff_id))]
  change c ^ r • iteratedFDeriv ℝ r g (c • x) = _
  rw [show iteratedFDeriv ℝ r g (c • x) = iteratedFDeriv ℝ r f (a + c • x) from
    iteratedFDeriv_comp_add_left r a (c • x)]

theorem jets_affine {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (a : ι → ℝ) (c : ℝ) :
    HasPolynomialJets (fun y => f (a + c • y)) := by
  have haff : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fun y : ι → ℝ => a + c • y) := by
    fun_prop
  refine ⟨hf.1.comp haff, fun r => ?_⟩
  obtain ⟨C, k, hC, hb⟩ := hf.2 r
  refine ⟨‖c‖ ^ r * C * (1 + ‖a‖ + ‖c‖) ^ k, k, by positivity, fun y => ?_⟩
  rw [iteratedFDeriv_affine hf, norm_smul, norm_pow]
  have ha : 1 + ‖a + c • y‖ ≤ (1 + ‖a‖ + ‖c‖) * (1 + ‖y‖) := by
    have h := norm_add_le a (c • y)
    rw [norm_smul] at h
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg y), norm_nonneg c, norm_nonneg y]
  calc
    _ ≤ ‖c‖ ^ r * (C * ((1 + ‖a‖ + ‖c‖) * (1 + ‖y‖)) ^ k) :=
      mul_le_mul_of_nonneg_left ((hb _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha k) hC)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem jets_angle_noise {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (m z : ι → ℝ) (θ : ℝ) :
    HasPolynomialJets (fun ζ => f (gaussianAngle m z ζ θ)) :=
  jets_affine hf (m + Real.cos θ • (z - m)) (Real.sin θ)

theorem score_as_linear_sum [DecidableEq ι] (P : Matrix ι ι ℝ) (m x : ι → ℝ) (i : ι) :
    gaussianScore m P x i = ∑ j, P⁻¹ i j * (x j - m j) := rfl

theorem jets_score [DecidableEq ι] (P : Matrix ι ι ℝ) (m : ι → ℝ) (i : ι) :
    HasPolynomialJets (fun x => gaussianScore m P x i) := by
  simp only [score_as_linear_sum]
  let g (j : ι) (x : ι → ℝ) := P⁻¹ i j * (x j - m j)
  have he : (fun x => ∑ j, g j x) = ∑ j, g j :=
    funext fun x => (Finset.sum_apply x univ g).symm
  change HasPolynomialJets (fun x => ∑ j, g j x)
  rw [he]
  exact jets_sum univ fun j _ =>
    jets_mul (jets_const _) (jets_sub (jets_proj j) (jets_const _))

theorem gaussian_ibp_score [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {g : (ι → ℝ) → ℝ} (hg : HasPolynomialJets g) (i : ι) :
    (∫ x, coordDeriv i g x ∂gaussianCoords 0 P) =
      ∫ x, gaussianScore 0 P x i * g x ∂gaussianCoords 0 P := by
  simpa only [coordDeriv, gaussianScore, sub_zero, single_dotProduct, one_mul] using
    (GaussianIBP.proof P g (Pi.single i 1) hP (hg.1.differentiable (by simp))
      (jets_integrable hg 0 P) (jets_integrable (jets_coordDeriv hg i) 0 P)
      (by
        simp only [single_dotProduct, one_mul]
        have h := jets_integrable (jets_mul (jets_score P 0 i) hg) 0 P
        change Integrable (fun x => gaussianScore 0 P x i * g x) _ at h
        simpa only [gaussianScore, sub_zero] using h))

theorem angle_noise_coordDeriv [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (m z ζ : ι → ℝ) (θ : ℝ) (i : ι) :
    coordDeriv i (fun x => f (gaussianAngle m z x θ)) ζ =
      Real.sin θ * coordDeriv i f (gaussianAngle m z ζ θ) := by
  have hd := (hf.1.differentiable (by simp) _).hasFDerivAt.comp ζ
    (angle_hasFDerivAt_noise m z ζ θ)
  change fderiv ℝ (f ∘ fun x => gaussianAngle m z x θ) ζ (Pi.single i 1) = _
  rw [hd.fderiv]
  simp [coordDeriv]

theorem mulVec_centered_score [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) (x : ι → ℝ) :
    P *ᵥ gaussianScore 0 P x = x := by
  simp only [gaussianScore, sub_zero, mulVec_mulVec,
    Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), one_mulVec]

theorem gaussian_ibp_cov [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {g : (ι → ℝ) → ℝ} (hg : HasPolynomialJets g) (i : ι) :
    (∫ x, x i * g x ∂gaussianCoords 0 P) =
      ∑ j, P i j * ∫ x, coordDeriv j g x ∂gaussianCoords 0 P := by
  have hi j : Integrable (fun x => P i j * (gaussianScore 0 P x j * g x))
      (gaussianCoords 0 P) :=
    (jets_integrable (jets_mul (jets_score P 0 j) hg) 0 P).const_mul _
  simp_rw [gaussian_ibp_score hP hg, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp_rw [← mul_assoc, ← sum_mul]
  exact congrArg (fun v : ι → ℝ => v i * g x) (mulVec_centered_score hP x).symm

private theorem angle_covariance_ibp [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f) (m z : ι → ℝ) (θ : ℝ) (i : ι) :
    (∫ ζ, ζ i * f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P) =
      Real.sin θ * ∑ j, P i j * ∫ ζ, coordDeriv j f (gaussianAngle m z ζ θ)
        ∂gaussianCoords 0 P := by
  rw [gaussian_ibp_cov hP (jets_angle_noise hf m z θ) i]
  simp_rw [angle_noise_coordDeriv hf, integral_const_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

end Homotopy

theorem GaussianAngleDerivative.proof : GaussianAngleDerivative.Stmt := by
  intro ι _ _ P m z f hP hf ν a i
  have hc : Continuous (Function.uncurry (fun (_ : ℝ) (ζ : ι → ℝ) => ζ i)) :=
    (continuous_apply i).comp continuous_snd
  have hb (θ : ℝ) (ζ : ι → ℝ) :
      ‖(fun (_ : ℝ) (x : ι → ℝ) => x i) θ ζ‖ ≤ 1 * (1 + ‖ζ‖) ^ (1 : ℕ) :=
    Homotopy.angle_coord_weight_bound i ζ
  refine ⟨(Homotopy.angle_avg_continuous P m z hf hc hb).integrableOn_Ioc, fun θ => ?_⟩
  exact ⟨Homotopy.angle_avg_integrable P m z hf hc hb θ,
    fun j => Homotopy.jets_integrable
      (Homotopy.jets_angle_noise (Homotopy.jets_coordDeriv hf j) m z θ) 0 P,
    Homotopy.angle_covariance_ibp hP hf m z θ i⟩

end SigmaModel.Bg
