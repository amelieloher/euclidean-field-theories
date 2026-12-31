module

public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Weak
import SigmaModel.Proofs.Bg.Gauss.Measure.IBP
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# GaussianInverseEnvelope

The leading angle field with the spatial derivative envelope at L3312 and L3574–L3591.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Set Matrix
open scoped Matrix

namespace SigmaModel.Bg
namespace GaussianInverse

variable {ι : Type*}

theorem angle_eq (m z w : ι → ℝ) (t : ℝ) :
    gaussianAngle m z w t = m + cos t • (z - m) + sin t • w := rfl

variable [Fintype ι]

private theorem hasFDerivAt_angle_noise (m z w : ι → ℝ) (t : ℝ) :
    HasFDerivAt (fun w => gaussianAngle m z w t)
      (sin t • ContinuousLinearMap.id ℝ (ι → ℝ)) w := by
  simp only [angle_eq]
  exact ((hasFDerivAt_id w).const_smul (sin t)).const_add _

theorem hasFDerivAt_angle_input (m z w : ι → ℝ) (t : ℝ) :
    HasFDerivAt (fun z => gaussianAngle m z w t)
      (cos t • ContinuousLinearMap.id ℝ (ι → ℝ)) z := by
  simp only [angle_eq]
  exact ((((hasFDerivAt_id z).sub_const m).const_smul (cos t)).const_add m).add_const _

variable [DecidableEq ι]

theorem opNorm_bound_of_coords {f : (ι → ℝ) → ℝ} {x : ι → ℝ} {a : ι → ℝ}
    (ha : ∀ j, |coordDeriv j f x| ≤ a j) : ‖fderiv ℝ f x‖ ≤ ∑ j, a j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun j _ =>
    (abs_nonneg _).trans (ha j)) fun v => ?_
  rw [fderiv_eq_coord_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (ha j) (norm_le_pi_norm v j) (norm_nonneg _)
    ((abs_nonneg _).trans (ha j))

theorem integrable_norm_polynomial (P : Matrix ι ι ℝ) (n : ℕ) :
    Integrable (fun w : ι → ℝ => (1 + ‖w‖) ^ n) (gaussianCoords 0 P) := by
  by_cases hn : n = 0
  · simp [hn]
  have h := ((memLp_const (1 : ℝ)).add
    (IsGaussian.memLp_id (gaussianCoords (0 : ι → ℝ) P) n (by simp)).norm).integrable_norm_pow hn
  simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one (norm_nonneg _))] using h

omit [DecidableEq ι] in
private theorem growth_from_derivative {F : (ι → ℝ) → ℝ} (hd : Differentiable ℝ F)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, ‖fderiv ℝ F x‖ ≤ K * (1 + ‖x‖)) (x : ι → ℝ) :
    ‖F x‖ ≤ (‖F 0‖ + K) * (1 + ‖x‖) ^ 2 := by
  have h := (convex_closedBall (0 : ι → ℝ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) (C := K * (1 + ‖x‖)) (x := 0) (y := x)
    (fun y hy => (hb y).trans (mul_le_mul_of_nonneg_left
      (add_le_add (show (1 : ℝ) ≤ 1 from le_rfl)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)) hK))
    (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall, dist_zero_right])
  calc
    ‖F x‖ ≤ ‖F x - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
    _ ≤ K * (1 + ‖x‖) * ‖x‖ + ‖F 0‖ := add_le_add (by simpa using h) le_rfl
    _ ≤ _ := by nlinarith [norm_nonneg x, norm_nonneg (F 0),
      mul_nonneg hK (norm_nonneg x), mul_nonneg (norm_nonneg (F 0)) (sq_nonneg ‖x‖),
      mul_nonneg (norm_nonneg (F 0)) (norm_nonneg x)]

omit [Fintype ι] [DecidableEq ι] in
private theorem angle_coord_abs_le (m z w : ι → ℝ) (t : ℝ) (j : ι) :
    |gaussianAngle m z w t j| ≤ |m j| + |z j - m j| + |w j| := by
  unfold gaussianAngle
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)

omit [DecidableEq ι] in
theorem angle_norm_le (m z w : ι → ℝ) (t : ℝ) :
    ‖gaussianAngle m z w t‖ ≤ ‖m‖ + ‖z - m‖ + ‖w‖ := by
  rw [angle_eq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

private theorem derivative_linear_growth {f : (ι → ℝ) → ℝ} {a : ι → ℝ}
    {B : Matrix ι ι ℝ} (ha : ∀ i, 0 ≤ a i) (hB : ∀ i j, 0 ≤ B i j)
    (hf : ∀ x j, |coordDeriv j f x| ≤ a j + ∑ v, B j v * |x v|) (x : ι → ℝ) :
    ‖fderiv ℝ f x‖ ≤ (∑ j, (a j + ∑ v, B j v)) * (1 + ‖x‖) := by
  refine (opNorm_bound_of_coords (hf x)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [add_mul, sum_mul]
  refine add_le_add (by nlinarith [ha j, norm_nonneg x]) (sum_le_sum fun v _ => ?_)
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x v).trans (by linarith)) (hB j v)

private theorem angle_noise_ibp {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (m z : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) (i : ι)
    (hF : Integrable (fun w => f (gaussianAngle m z w t)) (gaussianCoords 0 P))
    (hprod : Integrable (fun w => w i * f (gaussianAngle m z w t)) (gaussianCoords 0 P))
    (hD : ∀ j, Integrable (fun w => coordDeriv j f (gaussianAngle m z w t))
      (gaussianCoords 0 P)) :
    (∫ w, w i * f (gaussianAngle m z w t) ∂gaussianCoords 0 P) =
      sin t * ∑ j, P i j * ∫ w, coordDeriv j f (gaussianAngle m z w t) ∂gaussianCoords 0 P := by
  let F := fun w => f (gaussianAngle m z w t)
  let v := fun j => P i j
  let ν := gaussianCoords (0 : ι → ℝ) P
  have hfd : Differentiable ℝ F := fun w =>
    (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp w
      (hasFDerivAt_angle_noise m z w t)).differentiableAt
  have hd (w : ι → ℝ) :
      fderiv ℝ F w v = sin t * ∑ j, P i j * coordDeriv j f (gaussianAngle m z w t) := by
    have he : fderiv ℝ F w = _ := (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp w
      (hasFDerivAt_angle_noise m z w t)).fderiv
    rw [he]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, fderiv_eq_coord_sum, v]
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hs (w : ι → ℝ) : v ⬝ᵥ (P⁻¹ *ᵥ w) = w i := by
    change (P *ᵥ (P⁻¹ *ᵥ w)) i = w i
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), one_mulVec]
  have hdi : Integrable (fun w => fderiv ℝ F w v) ν := by
    simp only [hd]
    exact (integrable_finsetSum _ (fun j _ => (hD j).const_mul (P i j))).const_mul _
  have hsi : Integrable (fun w => (v ⬝ᵥ (P⁻¹ *ᵥ w)) * F w) ν := by
    simpa only [hs, F] using hprod
  have he := GaussianIBP.proof P F v hP hfd hF hdi hsi
  dsimp only at he
  simp only [hd, hs, F] at he
  rw [← he, integral_const_mul, integral_finsetSum _ (fun j _ => (hD j).const_mul _)]
  simp only [integral_const_mul]

private theorem angle_noise_integrable (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {a : ι → ℝ} {B : Matrix ι ι ℝ}
    (ha : ∀ j, 0 ≤ a j) (hB : ∀ j v, 0 ≤ B j v)
    (h : ∀ x j, |coordDeriv j f x| ≤ a j + ∑ v, B j v * |x v|) (i : ι) (t : ℝ) :
    Integrable (fun w => f (gaussianAngle m z w t)) (gaussianCoords 0 P) ∧
    Integrable (fun w => w i * f (gaussianAngle m z w t)) (gaussianCoords 0 P) := by
  let ν := gaussianCoords (0 : ι → ℝ) P
  let K := ∑ j, (a j + ∑ v, B j v)
  let L := 1 + ‖m‖ + ‖z - m‖
  let C := (‖f 0‖ + K) * L ^ 2
  have hK : 0 ≤ K := sum_nonneg fun j _ => add_nonneg (ha j) (sum_nonneg fun v _ => hB j v)
  have hL : 1 ≤ L := by dsimp [L]; linarith [norm_nonneg m, norm_nonneg (z - m)]
  have hCn : 0 ≤ C := by dsimp [C]; positivity
  have hc : Continuous (fun w => f (gaussianAngle m z w t)) := by
    simp only [angle_eq]
    have := hf.continuous
    fun_prop
  have hb (w : ι → ℝ) : ‖f (gaussianAngle m z w t)‖ ≤ C * (1 + ‖w‖) ^ 2 := by
    have hv : 1 + ‖gaussianAngle m z w t‖ ≤ L * (1 + ‖w‖) := calc
      _ ≤ L + ‖w‖ := by linarith [angle_norm_le m z w t]
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (norm_nonneg w)]
    refine (growth_from_derivative (hf.differentiable one_ne_zero) hK
      (derivative_linear_growth ha hB h) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 2)
      (by positivity)).trans_eq ?_
    dsimp [C]
    ring
  refine ⟨((integrable_norm_polynomial P 2).const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ hb), ?_⟩
  refine ((integrable_norm_polynomial P 3).const_mul C).mono'
    ((continuous_apply i).mul hc).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [norm_mul]
  calc
    _ ≤ (1 + ‖w‖) * (C * (1 + ‖w‖) ^ 2) := mul_le_mul
      ((norm_le_pi_norm w i).trans (by linarith)) (hb w) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem angle_derivative_moment {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (m z : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {a : ι → ℝ}
    {B : Matrix ι ι ℝ} (hB : ∀ j v, 0 ≤ B j v)
    (h : ∀ x j, |coordDeriv j f x| ≤ a j + ∑ v, B j v * |x v|) (t : ℝ) (j : ι) :
    let ν := gaussianCoords (0 : ι → ℝ) P
    let d := fun w => coordDeriv j f (gaussianAngle m z w t)
    Integrable d ν ∧ |∫ w, d w ∂ν| ≤ a j + ∑ v, B j v *
      (|m v| + |z v - m v| + sqrt (P v v)) := by
  intro ν d
  let b (v : ι) := |m v| + |z v - m v|
  let g (w : ι → ℝ) := a j + ∑ v, B j v * (b v + |w v|)
  have hi (v : ι) : Integrable (fun w : ι → ℝ => |w v|) ν :=
    ((coord_memLp P v 1 (by simp)).integrable le_rfl).norm
  have hs (v : ι) : Integrable (fun w => B j v * (b v + |w v|)) ν :=
    ((integrable_const _).add (hi v)).const_mul _
  have hg : Integrable g ν := (integrable_const _).add (integrable_finsetSum _ fun v _ => hs v)
  have hc : Continuous d := (continuous_coordDeriv hf j).comp (by
    simp only [angle_eq]
    fun_prop)
  have hb (w : ι → ℝ) : ‖d w‖ ≤ g w := (h _ j).trans
    (add_le_add le_rfl (sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (angle_coord_abs_le m z w t v) (hB j v)))
  refine ⟨hg.mono' hc.aestronglyMeasurable (ae_of_all _ hb), ?_⟩
  calc
    _ ≤ ∫ w, g w ∂ν := norm_integral_le_of_norm_le hg (ae_of_all _ hb)
    _ = a j + ∑ v, B j v * (b v + ∫ w, |w v| ∂ν) := by
      dsimp only [g]
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun v _ => hs v),
        integral_finsetSum _ (fun v _ => hs v)]
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [integral_add (integrable_const _) (hi v)]
      simp
    _ ≤ _ := add_le_add le_rfl (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (coord_abs_moment_le hP v)) (hB j v))

theorem integral_sin_angle : (∫ t in Ioc 0 (π / 2), sin t) = 1 := by
  rw [← intervalIntegral.integral_of_le (by positivity), integral_sin]
  simp

end GaussianInverse

open GaussianInverse

theorem GaussianInverseEnvelope.proof : GaussianInverseEnvelope.Stmt := by
  intro ι _ _ P m f a B hP hf ha hB h z i
  let ν := gaussianCoords (0 : ι → ℝ) P
  let I := Ioc 0 (π / 2)
  let c := fun j => a j + ∑ v, B j v * (|m v| + |z v - m v| + sqrt (P v v))
  let C := ∑ j, |P i j| * c j
  have hinner (t : ℝ) (ht : t ∈ I) :
      ‖∫ w, w i * f (gaussianAngle m z w t) ∂ν‖ ≤ sin t * C := by
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, pi_pos])
    have hd j := angle_derivative_moment hP.posSemidef m z hf hB h t j
    obtain ⟨hF, hp⟩ := angle_noise_integrable P m z hf ha hB h i t
    rw [angle_noise_ibp hP m z hf t i hF hp (fun j => (hd j).1), norm_mul,
      Real.norm_eq_abs, abs_of_nonneg hs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)) hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hd j).2 (abs_nonneg _)
  rw [← Real.norm_eq_abs, gaussianG0]
  have hdom : Integrable (fun t => sin t * C) (volume.restrict I) :=
    ((continuous_sin.intervalIntegrable 0 (π / 2)).1).mul_const _
  refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
  · exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono hinner
  · rw [integral_mul_const, integral_sin_angle, one_mul]

end SigmaModel.Bg
