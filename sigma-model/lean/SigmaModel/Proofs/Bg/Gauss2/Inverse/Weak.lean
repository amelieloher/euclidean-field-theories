module

public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Measurable
public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Moments
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# GaussianWeakInverse

The angle-integral alternative to the weak divergence at L3345–L3356 and L3362.
The rotation argument follows `ginv_weak` in an earlier survey.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Set

namespace SigmaModel.Bg
namespace GaussianInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem shift_law (P : Matrix ι ι ℝ) (m : ι → ℝ) :
    MeasurePreserving (fun x => m + x) (gaussianCoords 0 P) (gaussianCoords m P) where
  measurable := by fun_prop
  map_eq := by
    simp only [gaussianCoords, multivariateGaussian, WithLp.toLp_zero, zero_add]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

private theorem reflect_law (P : Matrix ι ι ℝ) (t : ℝ) :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) =>
        (cos t • p.1 + sin t • p.2, sin t • p.1 - cos t • p.2))
      ((gaussianCoords 0 P).prod (gaussianCoords 0 P))
      ((gaussianCoords 0 P).prod (gaussianCoords 0 P)) := by
  let ν := gaussianCoords (0 : ι → ℝ) P
  have rot (s : ℝ) : MeasurePreserving (ContinuousLinearMap.rotation (E := ι → ℝ) s)
      (ν.prod ν) (ν.prod ν) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (centered_mean P) s⟩
  have neg : MeasurePreserving (fun x : ι → ℝ => -x) ν ν := by
    have hπ := (measurePreserving_snd (μ := ν) (ν := ν)).comp (rot π)
    have he : (fun x : ι → ℝ => -x) ∘ Prod.snd =
        Prod.snd ∘ ContinuousLinearMap.rotation π := by
      funext p
      simp [ContinuousLinearMap.rotation_apply]
    exact ⟨by fun_prop, by
      rw [← (measurePreserving_snd (μ := ν) (ν := ν)).map_eq, Measure.map_map (by fun_prop)
        measurable_snd, he, hπ.map_eq, (measurePreserving_snd (μ := ν)).map_eq]⟩
  convert ((MeasurePreserving.id ν).prod neg).comp (rot t) using 1
  funext p
  simp [ContinuousLinearMap.rotation_apply, sub_eq_add_neg, add_comm]

private theorem bounded_field {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (m : ι → ℝ) {f : (ι → ℝ) → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ z, |f z| ≤ A) (z : ι → ℝ) (i : ι) :
    |gaussianG0 P m f z i| ≤ A * (π / 2) * sqrt (P i i) := by
  let ν := gaussianCoords (0 : ι → ℝ) P
  have ha : Integrable (fun x : ι → ℝ => |x i|) ν :=
    ((coord_memLp P i 1 (by simp)).integrable le_rfl).norm
  have hb (t : ℝ) : ‖∫ x, x i * f (gaussianAngle m z x t) ∂ν‖ ≤ A * sqrt (P i i) := by
    calc
      _ ≤ ∫ x, A * |x i| ∂ν := by
        refine norm_integral_le_of_norm_le (ha.const_mul A) (ae_of_all _ fun x => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm A]
        exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (coord_abs_moment_le hP i) hA
  rw [← Real.norm_eq_abs, gaussianG0]
  refine (norm_setIntegral_le_of_norm_le_const (by simp) fun t _ => hb t).trans_eq ?_
  rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem fderiv_eq_coord_sum (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i, coordDeriv i f x * v i := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single v
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, coordDeriv]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem continuous_coordDeriv {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (i : ι) :
    Continuous (coordDeriv i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem rotation_integral (P : Matrix ι ι ℝ) (m : ι → ℝ)
    {f φ : (ι → ℝ) → ℝ} {A C D : ℝ} (hf : Measurable f)
    (hA : ∀ x, |f x| ≤ A) (hφ : ContDiff ℝ 1 φ)
    (hC : ∀ x, |φ x| ≤ C) (hD : ∀ x, ‖fderiv ℝ φ x‖ ≤ D) :
    (∫ t in Ioc 0 (π / 2), ∫ p, f (gaussianAngle m (m + p.1) p.2 t) *
      fderiv ℝ φ (m + p.1) p.2 ∂(gaussianCoords 0 P).prod (gaussianCoords 0 P)) =
      (∫ x, f x * φ x ∂gaussianCoords m P) -
        (∫ x, f x ∂gaussianCoords m P) * (∫ x, φ x ∂gaussianCoords m P) := by
  let ν := gaussianCoords (0 : ι → ℝ) P
  let F (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :=
    f (m + p.1) * φ (m + (cos t • p.1 + sin t • p.2))
  let dF (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :=
    f (m + p.1) * fderiv ℝ φ (m + (cos t • p.1 + sin t • p.2))
      ((-sin t) • p.1 + cos t • p.2)
  have hAn := (abs_nonneg _).trans (hA 0)
  have hDn := (norm_nonneg _).trans (hD 0)
  have hφc := hφ.continuous
  have hφd := hφ.continuous_fderiv one_ne_zero
  have hnorm : Integrable (fun x : ι → ℝ => ‖x‖) ν := IsGaussian.integrable_id.norm
  have hb : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      A * D * (‖p.1‖ + ‖p.2‖)) (ν.prod ν) :=
    ((hnorm.comp_fst ν).add (hnorm.comp_snd ν)).const_mul _
  have hdb (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
      ‖dF t p‖ ≤ A * D * (‖p.1‖ + ‖p.2‖) := by
    dsimp only [dF]
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hA _) ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      (norm_nonneg _) hAn
    refine mul_le_mul (hD _) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hDn
    simp only [norm_smul, norm_neg, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _))
      (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))
  have hdm : Measurable (Function.uncurry dF) := by
    unfold Function.uncurry dF
    fun_prop
  have hdi (t : ℝ) : AEStronglyMeasurable (dF t) (ν.prod ν) :=
    (hdm.comp measurable_prodMk_left).aestronglyMeasurable
  have hFi (t : ℝ) : Integrable (F t) (ν.prod ν) := by
    unfold F
    refine (integrable_const (A * C)).mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hA _) (hC _) (abs_nonneg _) hAn
  have hder (t : ℝ) :
      HasDerivAt (fun s => ∫ p, F s p ∂ν.prod ν) (∫ p, dF t p ∂ν.prod ν) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := dF) Filter.univ_mem
      (Filter.Eventually.of_forall fun t => (hFi t).aestronglyMeasurable) (hFi t) (hdi t)
      (ae_of_all _ fun p t _ => hdb t p) hb (ae_of_all _ fun p t _ => ?_)).2
    have ht := (((hasDerivAt_cos t).smul_const p.1).add
      ((hasDerivAt_sin t).smul_const p.2)).const_add m
    exact (((hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ht).const_mul
      (f (m + p.1)))
  have hcont : Continuous (fun t => ∫ p, dF t p ∂ν.prod ν) := by
    refine continuous_of_dominated hdi (fun t => ae_of_all _ (hdb t)) hb
      (ae_of_all _ fun p => ?_)
    unfold dF
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π / 2)
    (fun t _ => hder t) (hcont.intervalIntegrable _ _)
  let k (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :=
    f (gaussianAngle m (m + p.1) p.2 t) * fderiv ℝ φ (m + p.1) p.2
  have hrot (t : ℝ) : (∫ p, dF t p ∂ν.prod ν) = -(∫ p, k t p ∂ν.prod ν) := by
    let S (p : (ι → ℝ) × (ι → ℝ)) :=
      (cos t • p.1 + sin t • p.2, sin t • p.1 - cos t • p.2)
    have hS : MeasurePreserving S (ν.prod ν) (ν.prod ν) := reflect_law P t
    have hk : Measurable (k t) := by
      unfold k gaussianAngle
      fun_prop
    have he := integral_map (μ := ν.prod ν) (f := k t)
      hS.measurable.aemeasurable hk.aestronglyMeasurable
    rw [hS.map_eq] at he
    rw [he, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hx : gaussianAngle m (m + (S p).1) (S p).2 t = m + p.1 := by
      funext i
      simp only [gaussianAngle, S, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        add_sub_cancel_left]
      nlinarith [congrArg (· * p.1 i) (sin_sq_add_cos_sq t)]
    dsimp only [dF, k]
    rw [hx]
    have hy : (S p).2 = -((-sin t) • p.1 + cos t • p.2) := by
      simp only [S, neg_smul, neg_add, neg_neg, sub_eq_add_neg]
    rw [hy, map_neg, mul_neg, neg_neg]
  have hzero : (∫ p, F 0 p ∂ν.prod ν) = ∫ x, f x * φ x ∂gaussianCoords m P := by
    simp only [F, cos_zero, sin_zero, zero_smul, one_smul, add_zero]
    rw [integral_fun_fst (fun x => f (m + x) * φ (m + x)), probReal_univ, one_smul]
    have hs := shift_law P m
    have hm : Measurable (fun x => f x * φ x) := by fun_prop
    exact (integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by rw [hs.map_eq])
  have hend : (∫ p, F (π / 2) p ∂ν.prod ν) =
      (∫ x, f x ∂gaussianCoords m P) * ∫ x, φ x ∂gaussianCoords m P := by
    simp only [F, cos_pi_div_two, sin_pi_div_two, zero_smul, one_smul, zero_add]
    rw [integral_prod_mul (fun x => f (m + x)) (fun x => φ (m + x))]
    have hs := shift_law P m
    have he (g : (ι → ℝ) → ℝ) (hg : Measurable g) :
        (∫ x, g x ∂gaussianCoords m P) = ∫ x, g (m + x) ∂ν := by
      rw [← hs.map_eq]
      exact integral_map hs.measurable.aemeasurable hg.aestronglyMeasurable
    rw [he f hf, he φ hφc.measurable]
  rw [intervalIntegral.integral_of_le (by positivity), hzero, hend] at hftc
  simp only [hrot, integral_neg] at hftc
  change (∫ t in Ioc 0 (π / 2), ∫ p, k t p ∂ν.prod ν) = _
  linarith

private theorem measurable_fixed (P : Matrix ι ι ℝ) (m : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) : Measurable (gaussianG0 P m f) := by
  have h := measurable_field (Ω := Unit) P (m := fun _ => m) (g := fun _ => f)
    measurable_const (hf.comp measurable_snd)
  exact h.comp (f := fun x => ((), x)) (measurable_const.prodMk measurable_id)

private theorem coordinate_fubini (P : Matrix ι ι ℝ) (m : ι → ℝ)
    {f d : (ι → ℝ) → ℝ} {A D : ℝ} (hf : Measurable f) (hd : Measurable d)
    (hA : ∀ x, |f x| ≤ A) (hD : ∀ x, |d x| ≤ D) (i : ι) :
    let ν := gaussianCoords 0 P
    let I := (volume : Measure ℝ).restrict (Ioc 0 (π / 2))
    let q := fun (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) =>
      d (m + p.1) * (p.2 i * f (gaussianAngle m (m + p.1) p.2 t))
    (∀ t, Integrable (q t) (ν.prod ν)) ∧
    Integrable (fun t => ∫ p, q t p ∂ν.prod ν) I ∧
    (∫ t, ∫ p, q t p ∂ν.prod ν ∂I) =
      ∫ x, d x * gaussianG0 P m f x i ∂gaussianCoords m P := by
  intro ν I q
  have hAn := (abs_nonneg _).trans (hA 0)
  have hDn := (abs_nonneg _).trans (hD 0)
  have hi : Integrable (fun w : ι → ℝ => D * A * |w i|) ν :=
    (((coord_memLp P i 1 (by simp)).integrable le_rfl).norm).const_mul _
  have hm : Measurable (Function.uncurry q) := by
    unfold Function.uncurry q gaussianAngle
    fun_prop
  have hb (t : ℝ) (x w : ι → ℝ) : ‖q t (x, w)‖ ≤ D * A * |w i| := by
    dsimp only [q]
    rw [norm_mul, norm_mul]
    simp only [Real.norm_eq_abs]
    calc
      _ ≤ D * (|w i| * A) := mul_le_mul (hD _) (mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hDn
      _ = _ := by ring
  have hint (t : ℝ) : Integrable (q t) (ν.prod ν) :=
    (hi.comp_snd ν).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun p => hb t p.1 p.2)
  have hprod : Integrable (Function.uncurry q) (I.prod (ν.prod ν)) :=
    ((hi.comp_snd ν).comp_snd I).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun p => hb p.1 p.2.1 p.2.2)
  refine ⟨hint, hprod.integral_prod_left, ?_⟩
  rw [integral_integral_swap hprod]
  have hp : Integrable (fun p => ∫ t, q t p ∂I) (ν.prod ν) := hprod.swap.integral_prod_left
  rw [integral_prod _ hp]
  have hs := shift_law P m
  have hg := measurable_fixed P m hf
  rw [← hs.map_eq, integral_map (f := fun x => d x * gaussianG0 P m f x i)
    hs.measurable.aemeasurable
    (hd.mul ((measurable_pi_apply i).comp hg)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : Integrable (Function.uncurry fun t w => q t (x, w)) (I.prod ν) :=
    (hi.comp_snd I).mono' (hm.comp (by fun_prop : Measurable
      (fun p : ℝ × (ι → ℝ) => (p.1, (x, p.2))))).aestronglyMeasurable
      (ae_of_all _ fun p => hb p.1 x p.2)
  dsimp only
  rw [← integral_integral_swap hx]
  simp only [q, integral_const_mul, gaussianG0]
  rfl

/-- A measurable, uniformly bounded scalar function is integrable under a finite law. -/
theorem integrable_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {A : ℝ}
    (hA : ∀ x, |f x| ≤ A) : Integrable f μ :=
  (integrable_const A).mono' hf.aestronglyMeasurable (ae_of_all _ hA)

private theorem weak_pairing (P : Matrix ι ι ℝ) (m : ι → ℝ)
    {f φ : (ι → ℝ) → ℝ} {A C D : ℝ} (hf : Measurable f) (hA : ∀ x, |f x| ≤ A)
    (hφ : ContDiff ℝ 1 φ) (hC : ∀ x, |φ x| ≤ C) (hD : ∀ x, ‖fderiv ℝ φ x‖ ≤ D)
    (hi : ∀ i, Integrable (fun x => coordDeriv i φ x * gaussianG0 P m f x i)
      (gaussianCoords m P)) :
    (∫ x, ∑ i, coordDeriv i φ x * gaussianG0 P m f x i ∂gaussianCoords m P) =
      ∫ x, (f x - ∫ y, f y ∂gaussianCoords m P) * φ x ∂gaussianCoords m P := by
  have hc (i : ι) (x : ι → ℝ) : |coordDeriv i φ x| ≤ D := by
    exact ((fderiv ℝ φ x).le_opNorm (Pi.single i 1)).trans (by simpa [Pi.norm_single] using hD x)
  have hq (i : ι) := coordinate_fubini P m hf (continuous_coordDeriv hφ i).measurable hA (hc i) i
  have hrot := rotation_integral P m hf hA hφ hC hD
  have he (t : ℝ) : (∫ p, f (gaussianAngle m (m + p.1) p.2 t) *
      fderiv ℝ φ (m + p.1) p.2 ∂(gaussianCoords 0 P).prod (gaussianCoords 0 P)) =
      ∑ i, ∫ p, coordDeriv i φ (m + p.1) * (p.2 i *
        f (gaussianAngle m (m + p.1) p.2 t)) ∂(gaussianCoords 0 P).prod (gaussianCoords 0 P) := by
    rw [← integral_finsetSum _ (fun i _ => (hq i).1 t)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [fderiv_eq_coord_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [integral_finsetSum _ (fun i _ => hi i), ← sum_congr rfl (fun i _ => (hq i).2.2),
    ← integral_finsetSum _ (fun i _ => (hq i).2.1)]
  simp_rw [← he]
  rw [hrot]
  have hfφ := integrable_of_bound (μ := gaussianCoords m P) (f := fun x => f x * φ x)
    (hf.mul hφ.continuous.measurable)
    (A := A * C) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hA x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))
  have hφi := integrable_of_bound (μ := gaussianCoords m P) hφ.continuous.measurable hC
  simp only [sub_mul]
  rw [integral_sub hfφ (hφi.const_mul _), integral_const_mul]

end GaussianInverse

open GaussianInverse

theorem GaussianWeakInverse.proof : GaussianWeakInverse.Stmt := by
  intro ι _ _ P m f A hP hAn hf hA μ u
  have hu := measurable_fixed P m hf
  have hb := bounded_field hP.posSemidef m hAn hA
  refine ⟨integrable_of_bound hf hA, hu, hb, ?_⟩
  intro φ hφ l r
  obtain ⟨hc, C, D, ht⟩ := hφ
  have hC x := (ht x).1
  have hD x := (ht x).2
  have hdi (i : ι) (x : ι → ℝ) : |coordDeriv i φ x| ≤ D :=
    ((fderiv ℝ φ x).le_opNorm (Pi.single i 1)).trans (by simpa [Pi.norm_single] using hD x)
  have hi (i : ι) : Integrable (fun x => coordDeriv i φ x * u x i) μ := by
    refine integrable_of_bound ((continuous_coordDeriv hc i).measurable.mul
      ((measurable_pi_apply i).comp hu)) (A := D * (A * (π / 2) * sqrt (P i i))) fun x => ?_
    rw [abs_mul]
    exact mul_le_mul (hdi i x) (hb x i) (abs_nonneg _) ((abs_nonneg _).trans (hdi i x))
  have hr : Integrable r μ := by
    dsimp only [r]
    refine integrable_of_bound ((hf.sub_const _).mul hc.continuous.measurable)
      (A := (A + |∫ y, f y ∂μ|) * C) fun x => ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hA x) le_rfl))
      (hC x) (abs_nonneg _) (by positivity)
  exact ⟨integrable_finsetSum _ (fun i _ => hi i), hr,
    weak_pairing P m hf hA hc hC hD hi⟩

end SigmaModel.Bg
