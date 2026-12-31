module

public import Mathlib.MeasureTheory.Function.L2Space
public import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Ehrhard.GaussianHeat
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Ehrhard.GaussianHeatCenter
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Gaussian.IntegrationByParts
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Bessel's inequality for centered observables

For a Gaussian heat average, the coordinate functions form an orthonormal family
after division by their standard deviation. The square sum of the integrals
against those coordinates, applied to the centered input, is bounded by the
variance. This gives the gradient estimate for the symmetric free heat splitting.
-/

open MeasureTheory ProbabilityTheory
open KPZ.Ehrhard (shiftAverage)
open KPZ.Ehrhard.Gaussian (coordinateDerivative standardGaussianMeasure)
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.FormBound

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private theorem toLp_real_inner {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hxf hxg
  simp only [hxf, hxg, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Bessel's inequality for a finite collection of square-integrable observables. -/
public theorem sum_sq_integral_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : E → ℝ} (hf : MemLp f 2 μ) {u : ι → E → ℝ}
    (hu : ∀ i, MemLp (u i) 2 μ)
    (horth : ∀ i j, (∫ x, u i x * u j x ∂μ) = if i = j then 1 else 0) :
    ∑ i, (∫ x, u i x * f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let v : ι → Lp ℝ 2 μ := fun i => (hu i).toLp (u i)
  have hv : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    exact (toLp_real_inner (hu i) (hu j)).trans (horth i j)
  have h := hv.sum_inner_products_le (s := Finset.univ) (hf.toLp f)
  have hn : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, toLp_real_inner hf hf]
    simp only [pow_two]
  simpa only [v, toLp_real_inner, hn, Real.norm_eq_abs, sq_abs] using h

private theorem stdGauss_eval_memLp {n : ℕ} (i : Fin n) :
    MemLp (fun x : Fin n → ℝ => x i) 2 (standardGaussianMeasure n) := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  exact h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)

private theorem stdGauss_eval_mean {n : ℕ} (i : Fin n) :
    (∫ x, x i ∂standardGaussianMeasure n) = 0 := by
  rw [standardGaussianMeasure, integral_eval, integral_id_gaussianReal]

private theorem stdGauss_eval_orth {n : ℕ} (i j : Fin n) :
    (∫ x, x i * x j ∂standardGaussianMeasure n) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true, standardGaussianMeasure]
    have hi : AEStronglyMeasurable (fun x : ℝ => x * x) (gaussianReal 0 1) :=
      (continuous_id.mul continuous_id).aestronglyMeasurable
    rw [integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
      (i := i) (f := fun x : ℝ => x * x) hi]
    have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
    simpa [variance_id_gaussianReal, integral_id_gaussianReal, pow_two] using (variance_eq_sub h).symm
  · simp only [hij, ite_false]
    have hi : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i) (standardGaussianMeasure n) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    rw [((hi.indepFun hij).integral_fun_mul_eq_mul_integral
      (stdGauss_eval_memLp i).aestronglyMeasurable (stdGauss_eval_memLp j).aestronglyMeasurable),
      stdGauss_eval_mean, zero_mul]

/-- For Gaussian averaging, the correlations with the coordinate directions cost at most
the variance of the averaged observable. -/
public theorem stdGauss_sum_sq_integral_mul_le {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp f 2 (standardGaussianMeasure n)) :
    ∑ i, (∫ x, x i * f x ∂standardGaussianMeasure n) ^ 2 ≤
      (∫ x, f x ^ 2 ∂standardGaussianMeasure n) - (∫ x, f x ∂standardGaussianMeasure n) ^ 2 := by
  let μ := standardGaussianMeasure n
  let a := ∫ x, f x ∂μ
  have hc : MemLp (fun x => f x - a) 2 μ := hf.sub (memLp_const a)
  have he (i : Fin n) : (∫ x, x i * (f x - a) ∂μ) = ∫ x, x i * f x ∂μ := by
    simp_rw [mul_sub]
    have hi : Integrable (fun x => x i * f x) μ :=
      (stdGauss_eval_memLp i).integrable_mul hf
    have hj : Integrable (fun x : Fin n → ℝ => x i * a) μ :=
      ((stdGauss_eval_memLp i).integrable one_le_two).mul_const a
    rw [integral_sub hi hj,
      integral_mul_const, stdGauss_eval_mean, zero_mul, sub_zero]
  have h := sum_sq_integral_mul_le hc stdGauss_eval_memLp stdGauss_eval_orth
  simp_rw [he] at h
  have hr := variance_eq_integral hf.aemeasurable
  rw [variance_eq_sub hf] at hr
  exact h.trans_eq hr.symm

private theorem shiftAverage_coordinate_moment {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ x, ‖f x‖ ≤ B) (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ D)
    (x : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    (∫ z, z i * f (x + c • z) ∂standardGaussianMeasure n) =
      c * coordinateDerivative (fun y => shiftAverage f y c) i x := by
  let e : Fin n → ℝ := Pi.single i 1
  have hpoly : KPZ.Ehrhard.HasPolynomiallyBoundedCoordinateDerivatives f :=
    ⟨hf, B + D, add_nonneg hB hD, 0,
      fun z => by simpa using (hb z).trans (le_add_of_nonneg_right hD),
      fun j z => by
        have h := (fderiv ℝ f z).le_opNorm (Pi.single j (1 : ℝ))
        simp only [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
        simpa [coordinateDerivative] using add_le_add (hb z) (h.trans (hd z))⟩
  let F : (Fin n → ℝ) → ℝ := fun z => f (x + c • z)
  have hF : ContDiff ℝ 1 F := hf.comp (contDiff_const.add (contDiff_id.const_smul c))
  have hFd (z : Fin n → ℝ) :
      fderiv ℝ F z = c • fderiv ℝ f (x + c • z) := by
    have hi : HasFDerivAt (fun y : Fin n → ℝ => x + c • y)
        (c • ContinuousLinearMap.id ℝ (Fin n → ℝ)) z := by
      convert ((hasFDerivAt_id z).const_smul c).const_add x using 1
      rfl
    have ho := (hf.differentiable_one (x + c • z)).hasFDerivAt.comp z hi
    change fderiv ℝ (f ∘ fun y => x + c • y) z = _
    rw [ho.fderiv]
    ext v
    simp
  have hgrowth : ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
      ∀ z, |F z| + ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖) ^ d := by
    refine ⟨B + |c| * D, 0, by positivity, fun z => ?_⟩
    rw [hFd, norm_smul, pow_zero, mul_one, Real.norm_eq_abs]
    exact add_le_add (hb _) (mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _))
  have hparts := KPZ.Ehrhard.Gaussian.standardGaussian_integration_by_parts hF hgrowth i
  have hcenter := KPZ.Ehrhard.hasFDerivAt_shiftAverage_center hpoly x c
  calc
    _ = ∫ z, coordinateDerivative F i z ∂standardGaussianMeasure n := hparts
    _ = c * ∫ z, fderiv ℝ f (x + c • z) e ∂standardGaussianMeasure n := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      rw [coordinateDerivative, hFd]
      rfl
    _ = _ := by
      rw [← ContinuousLinearMap.integral_apply hcenter.1 e, coordinateDerivative, hcenter.2.1.fderiv]

/-- The gradient square of a Gaussian average is controlled by its variance. -/
public theorem shiftAverage_gradient_sq_le {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (x : Fin n → ℝ) (c : ℝ) :
    c ^ 2 * ∑ i, (coordinateDerivative (fun y => shiftAverage f y c) i x) ^ 2 ≤
      (∫ z, f (x + c • z) ^ 2 ∂standardGaussianMeasure n) - (shiftAverage f x c) ^ 2 := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by norm_num))
  have hf₂ : MemLp (fun z => f (x + c • z)) 2 (standardGaussianMeasure n) :=
    (memLp_const (max B 0)).mono' (by fun_prop) (ae_of_all _ fun z => (hB _).trans (le_max_left _ _))
  have h := stdGauss_sum_sq_integral_mul_le hf₂
  simp_rw [shiftAverage_coordinate_moment hf (le_max_right B 0) (le_max_right D 0)
    (fun z => (hB z).trans (le_max_left _ _)) (fun z => (hD z).trans (le_max_left _ _)) x c,
    mul_pow, ← Finset.mul_sum] at h
  exact h

/-- The spatial integral of the gradient estimate is controlled by the loss of square norm
under free Gaussian averaging. -/
public theorem integral_shiftAverage_gradient_sq_le {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {c : ℝ} (hc : c ≠ 0) :
    c ^ 2 * (∫ x, ∑ i, (coordinateDerivative (fun y => shiftAverage f y c) i x) ^ 2) ≤
      (∫ x, f x ^ 2) - (∫ x, (shiftAverage f x c) ^ 2) := by
  let μ := standardGaussianMeasure n
  let P (x : Fin n → ℝ) := shiftAverage f x c
  let G (x : Fin n → ℝ) := ∑ i, (coordinateDerivative P i x) ^ 2
  let A (x z : Fin n → ℝ) := f (x + c • z) ^ 2
  have hm : StronglyMeasurable (Function.uncurry A) := by
    apply Continuous.stronglyMeasurable
    unfold A Function.uncurry
    exact (hf.continuous.comp (continuous_fst.add (continuous_snd.const_smul c))).pow 2
  have hf₂ : Integrable (fun x => f x ^ 2) := by
    refine (hf.continuous.pow 2).integrable_of_hasCompactSupport ?_
    rw [pow_two]
    exact hs.mul_right
  have hAint : Integrable (Function.uncurry A) (volume.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun z => (measurePreserving_add_right volume (c • z)).integrable_comp_of_integrable hf₂
    · have hA (z : Fin n → ℝ) : ∫ x, ‖A x z‖ = ∫ x, f x ^ 2 := by
        calc
          _ = ∫ x, f (x + c • z) ^ 2 := by
            exact integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (sq_nonneg _))
          _ = _ := integral_add_right_eq_self (fun x => f x ^ 2) (c • z)
      change Integrable (fun z => ∫ x, ‖A x z‖) μ
      simp_rw [hA]
      exact integrable_const _
  have hAid : ∫ x, ∫ z, A x z ∂μ = ∫ x, f x ^ 2 := by
    rw [integral_integral_swap hAint]
    have htr (z : Fin n → ℝ) : ∫ x, A x z = ∫ x, f x ^ 2 :=
      integral_add_right_eq_self (fun x => f x ^ 2) (c • z)
    simp_rw [htr]
    simp
  have hAm : Integrable (fun x => ∫ z, A x z ∂μ) := hAint.integral_prod_left
  have hPm : StronglyMeasurable P := by
    have hmP : StronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => f (p.1 + c • p.2)) :=
      (hf.continuous.comp (continuous_fst.add (continuous_snd.const_smul c))).stronglyMeasurable
    exact hmP.integral_prod_right'
  have hGm : Measurable G := by
    unfold G coordinateDerivative
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_fderiv_apply_const ℝ P (Pi.single i (1 : ℝ))).pow_const 2
  have hvar (x : Fin n → ℝ) : c ^ 2 * G x ≤ (∫ z, A x z ∂μ) - P x ^ 2 :=
    shiftAverage_gradient_sq_le hf hs x c
  have hG₀ (x : Fin n → ℝ) : 0 ≤ G x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hPi : Integrable (fun x => P x ^ 2) := by
    refine hAm.mono_nonneg (hPm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => sq_nonneg _) ?_
    exact ae_of_all _ fun x => by linarith only [hvar x, mul_nonneg (sq_nonneg c) (hG₀ x)]
  have hGi : Integrable G := by
    refine (hAm.const_mul (c ^ 2)⁻¹).mono_nonneg hGm.aestronglyMeasurable (ae_of_all _ hG₀) ?_
    exact ae_of_all _ fun x => by
      rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_ne_zero hc), mul_comm]
      exact (hvar x).trans (sub_le_self _ (sq_nonneg _))
  have h := integral_mono (hGi.const_mul (c ^ 2)) (hAm.sub hPi) hvar
  change (∫ x, c ^ 2 * G x) ≤ ∫ x, (∫ z, A x z ∂μ) - P x ^ 2 at h
  rw [integral_const_mul, integral_sub hAm hPi, hAid] at h
  exact h

end KPZ.Foundations.FormBound
