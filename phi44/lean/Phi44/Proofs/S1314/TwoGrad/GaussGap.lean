module

public import Phi44.Proofs.S1314.TwoGrad.GaussRot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A finite-dimensional Gaussian Poincaré inequality from the rotation of two
independent Gaussian samples. A positive gap suffices in Step 3 of Lemma 5.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Interval

namespace Phi44.Proofs.TwoGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_rotation_path {f : E → ℝ} (hf : Differentiable ℝ f)
    (t : ℝ) (p : E × E) :
    HasDerivAt (fun s => f (gaussRotation s p).1)
      (fderiv ℝ f (gaussRotation t p).1 (gaussRotation t p).2) t := by
  have H := ((Real.hasDerivAt_cos t).smul_const p.1).add
    ((Real.hasDerivAt_sin t).smul_const p.2)
  exact (hf (gaussRotation t p).1).hasFDerivAt.comp_hasDerivAt t H

private theorem gauss_sq_integral_interval {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (ha : 0 < a) :
    (∫ t in (0 : ℝ)..a, g t) ^ 2 ≤ a * ∫ t in (0 : ℝ)..a, g t ^ 2 := by
  let m := (∫ t in (0 : ℝ)..a, g t) / a
  have hI : IntervalIntegrable g volume 0 a := hg.intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (fun x => g x ^ 2) volume 0 a := (hg.pow 2).intervalIntegrable _ _
  have hh := intervalIntegral.integral_nonneg (μ := volume) ha.le (f := fun t => (g t - m) ^ 2)
    (fun t _ => sq_nonneg _)
  have he (t : ℝ) : (g t - m) ^ 2 = g t ^ 2 - (2 * m) * g t + m ^ 2 := by ring
  simp_rw [he] at hh
  rw [intervalIntegral.integral_add (hI₂.sub (hI.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hI₂ (hI.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
  have h := mul_nonneg ha.le hh
  dsimp only [m] at h
  have hEq : a * ((∫ t in (0 : ℝ)..a, g t ^ 2) -
      2 * ((∫ t in (0 : ℝ)..a, g t) / a) * (∫ t in (0 : ℝ)..a, g t) +
        a * ((∫ t in (0 : ℝ)..a, g t) / a) ^ 2) =
      a * (∫ t in (0 : ℝ)..a, g t ^ 2) - (∫ t in (0 : ℝ)..a, g t) ^ 2 := by
    field_simp [ha.ne']
    ring
  rw [hEq] at h
  exact sub_nonneg.mp h

private theorem gauss_dual_integral_sq (L : StrongDual ℝ E) :
    (∫ z, (L z) ^ 2 ∂stdGaussian E) = ‖L‖ ^ 2 := by
  have hm : MemLp L 2 (stdGaussian E) :=
    L.comp_memLp' (IsGaussian.memLp_two_id (μ := stdGaussian E))
  have h := variance_dual_stdGaussian L
  rwa [variance_eq_sub hm, integral_strongDual_stdGaussian, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at h

private theorem gauss_rotation_energy {f : E → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ)
    {K : ℝ} (hdf : ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    (∫ p, (fderiv ℝ f (gaussRotation t p).1 (gaussRotation t p).2) ^ 2
      ∂(stdGaussian E).prod (stdGaussian E)) = ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂stdGaussian E := by
  let μ := stdGaussian E
  let g (p : E × E) := (fderiv ℝ f p.1 p.2) ^ 2
  have hg : Continuous g :=
    (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd).pow 2
  have hN : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (μ.prod μ) :=
    (IsGaussian.memLp_two_id (μ := μ)).norm.integrable_sq.comp_snd μ
  have hi : Integrable g (μ.prod μ) := by
    refine (hN.const_mul (K ^ 2)).mono' hg.aestronglyMeasurable ?_
    filter_upwards with p
    have H := ((fderiv ℝ f p.1).le_opNorm p.2).trans
      (mul_le_mul_of_nonneg_right (hdf p.1) (norm_nonneg _))
    simpa only [g, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      sq_abs, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) H 2
  change (∫ p, g (gaussRotation t p) ∂μ.prod μ) = _
  have hm := gauss_rotation_preserving (E := E) t
  rw [← integral_map hm.measurable.aemeasurable (hg.aestronglyMeasurable (μ := (μ.prod μ).map
    (gaussRotation t))), hm.map_eq, integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun y => gauss_dual_integral_sq (fderiv ℝ f y))

omit [BorelSpace E] in
private theorem gauss_integral_diff_sq {f : E → ℝ}
    (hf : MemLp f 2 (stdGaussian E)) :
    (∫ p : E × E, (f p.1 - f p.2) ^ 2 ∂(stdGaussian E).prod (stdGaussian E)) =
      2 * Var[f; stdGaussian E] := by
  let μ := stdGaussian E
  have hi := hf.integrable (by norm_num)
  have hi₀ : Integrable (fun p : E × E => f p.1 ^ 2) (μ.prod μ) := hf.integrable_sq.comp_fst μ
  have hi₁ : Integrable (fun p : E × E => f p.2 ^ 2) (μ.prod μ) := hf.integrable_sq.comp_snd μ
  have hi₂ : Integrable (fun p : E × E => f p.1 * f p.2) (μ.prod μ) := hi.mul_prod hi
  have he (p : E × E) : (f p.1 - f p.2) ^ 2 =
      f p.1 ^ 2 + f p.2 ^ 2 - 2 * (f p.1 * f p.2) := by ring
  have hi₀₁ : Integrable (fun p : E × E => f p.1 ^ 2 + f p.2 ^ 2) (μ.prod μ) :=
    hi₀.add hi₁
  simp_rw [he]
  change (∫ p : E × E, f p.1 ^ 2 + f p.2 ^ 2 - 2 * (f p.1 * f p.2) ∂μ.prod μ) = _
  rw [integral_sub hi₀₁ (hi₂.const_mul 2), integral_add hi₀ hi₁, integral_const_mul,
    integral_prod_mul, variance_eq_sub hf]
  have hfst : (∫ p : E × E, f p.1 ^ 2 ∂μ.prod μ) = ∫ y, f y ^ 2 ∂μ := by
    have H := measurePreserving_fst (μ := μ) (ν := μ)
    rw [← integral_map H.measurable.aemeasurable ((hf.integrable_sq.aestronglyMeasurable).mono_ac
      (show (μ.prod μ).map Prod.fst ≪ μ by rw [H.map_eq])), H.map_eq]
  have hsnd : (∫ p : E × E, f p.2 ^ 2 ∂μ.prod μ) = ∫ y, f y ^ 2 ∂μ := by
    have H := measurePreserving_snd (μ := μ) (ν := μ)
    rw [← integral_map H.measurable.aemeasurable ((hf.integrable_sq.aestronglyMeasurable).mono_ac
      (show (μ.prod μ).map Prod.snd ≪ μ by rw [H.map_eq])), H.map_eq]
  rw [hfst, hsnd]
  simp only [Pi.pow_apply, μ]
  ring

/-- Gaussian Poincaré for smooth bounded functions with bounded derivative.
The rotation argument gives the constant (pi^2/8). -/
public theorem gauss_spectral_gap {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {K : ℝ} (hK : 0 ≤ K) (hf₀ : ∀ x, ‖f x‖ ≤ K) (hf₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    Var[f; stdGaussian E] ≤
      (Real.pi ^ 2 / 8) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  let μ := stdGaussian E
  let ν := μ.prod μ
  let a := Real.pi / 2
  let σ : Measure ℝ := volume.restrict (Ioc 0 a)
  let G (t : ℝ) (p : E × E) :=
    fderiv ℝ f (gaussRotation t p).1 (gaussRotation t p).2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hd := hf.differentiable one_ne_zero
  have hg : Continuous (fun q : ℝ × (E × E) => G q.1 q.2) := by
    have H : Continuous (fun q : ℝ × (E × E) => gaussRotation q.1 q.2) := by
      unfold gaussRotation
      fun_prop
    exact ((hf.continuous_fderiv one_ne_zero).comp (continuous_fst.comp H)).clm_apply
      (continuous_snd.comp H)
  have hpt (p : E × E) :
      (f p.1 - f p.2) ^ 2 ≤ a * ∫ t, G t p ^ 2 ∂σ := by
    have hcont : Continuous fun t => G t p := hg.comp (continuous_id.prodMk continuous_const)
    have hpath (t : ℝ) := gauss_rotation_path hd t p
    have he : (∫ t in (0 : ℝ)..a, G t p) =
        f (gaussRotation a p).1 - f (gaussRotation 0 p).1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t) (hcont.intervalIntegrable 0 a)
    have hends : f (gaussRotation a p).1 - f (gaussRotation 0 p).1 = f p.2 - f p.1 := by
      simp only [gaussRotation, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero,
        Real.sin_zero, zero_smul, one_smul, zero_add, add_zero, a]
    rw [hends] at he
    have H := gauss_sq_integral_interval hcont ha
    rw [he, intervalIntegral.integral_of_le ha.le] at H
    simpa only [← neg_sub (f p.1) (f p.2), neg_sq, σ] using H
  have hmem : MemLp f 2 μ := by
    refine memLp_of_bounded (a := -K) (b := K) (ae_of_all _ fun x => ?_)
      hf.continuous.aestronglyMeasurable 2
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hf₀ x)
  have hD : Integrable (fun p : E × E => (‖p.1‖ + ‖p.2‖) ^ 2) ν := by
    have H : MemLp (fun x : E => ‖x‖) 2 μ := (IsGaussian.memLp_two_id (μ := μ)).norm
    have h₁ : MemLp (fun p : E × E => ‖p.1‖) 2 ν :=
      H.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
    have h₂ : MemLp (fun p : E × E => ‖p.2‖) 2 ν :=
      H.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
    exact (h₁.add h₂).integrable_sq
  have hG : Integrable (fun q : ℝ × (E × E) => G q.1 q.2 ^ 2) (σ.prod ν) := by
    have H : Integrable (fun q : ℝ × (E × E) => K ^ 2 * (‖q.2.1‖ + ‖q.2.2‖) ^ 2)
        (σ.prod ν) := (hD.const_mul _).comp_snd σ
    refine H.mono' (hg.pow 2).aestronglyMeasurable ?_
    filter_upwards with ⟨t, p⟩
    have hv : ‖(gaussRotation t p).2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    have hh := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (gaussRotation t p).1)
      (gaussRotation t p).2).trans (mul_le_mul (hf₁ _) hv (norm_nonneg _) hK)
    simpa only [Prod.mk.eta, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      sq_abs, mul_pow, G] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  have h₁ : MemLp (fun p : E × E => f p.1) 2 ν :=
    hmem.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have h₂ : MemLp (fun p : E × E => f p.2) 2 ν :=
    hmem.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  have HLeft : Integrable (fun p : E × E => (f p.1 - f p.2) ^ 2) ν :=
    (h₁.sub h₂).integrable_sq
  have HRight := hG.swap.integral_prod_left.const_mul a
  have hh := integral_mono HLeft HRight hpt
  change (∫ p : E × E, (f p.1 - f p.2) ^ 2 ∂ν) ≤ ∫ p, a * (∫ t, G t p ^ 2 ∂σ) ∂ν at hh
  have hswap : Integrable (Function.uncurry (fun p t => G t p ^ 2)) (ν.prod σ) := hG.swap
  rw [gauss_integral_diff_sq hmem, integral_const_mul, integral_integral_swap hswap] at hh
  have he : (∫ t, ∫ p, G t p ^ 2 ∂ν ∂σ) =
      ∫ _t : ℝ, (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E) ∂σ :=
    integral_congr_ae (ae_of_all _ fun t => gauss_rotation_energy hf t hf₁)
  change 2 * Var[f; stdGaussian E] ≤ a * (∫ t, ∫ p, G t p ^ 2 ∂ν ∂σ) at hh
  rw [he] at hh
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hh
  dsimp only [a] at hh
  nlinarith only [hh]

end Phi44.Proofs.TwoGrad
