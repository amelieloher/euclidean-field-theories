module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianAverage
import Phi44Eps.Proofs.Foundations.Reversible.Flow.HeatQuotient
import Phi44Eps.Proofs.Foundations.Reversible.Flow.EntropyCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak Brownian generator for bounded drift

The generator with variance rate two is derived by adding the contribution of the first-order drift to the
Gaussian difference. The hypothesis of a bounded drift is removed later by localization.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter Asymptotics
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)

private theorem driftDifference_norm {f : EuclideanSpace ℝ ι → ℝ}
    {L : ℝ≥0} (hL : LipschitzWith L f) {B : ℝ} (hB : ∀ x, ‖∇ Ψ x‖ ≤ B)
    (x : EuclideanSpace ℝ ι) (w : Wiener.WienerPath ι) {t : ℝ} (ht : 0 < t) :
    ‖(f (gradientDiffusionPath Ψ hΨ K hess x w t.toNNReal) -
      f (x + (w t.toNNReal - w 0))) / t‖ ≤ (L : ℝ) * B := by
  let X (s : ℝ) := gradientDiffusionPath Ψ hΨ K hess x w s.toNNReal
  let Y := x + (w t.toNNReal - w 0)
  rw [norm_div, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
  refine (hL.norm_sub_le (X t) Y).trans ?_
  have h : X t - Y = -(∫ s in 0..t, ∇ Ψ (X s)) := by
    change gradientDiffusionPath Ψ hΨ K hess x w t.toNNReal - Y = _
    rw [gradientDiffusionPath_apply, Real.coe_toNNReal _ ht.le]
    dsimp only [Y]
    abel
  rw [h, norm_neg, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun s => ∇ Ψ (X s)) (fun s _ => hB (X s))
  simpa only [sub_zero, abs_of_nonneg ht.le] using hh

private theorem driftDifference_tendsto {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : ∀ x, ‖∇ Ψ x‖ ≤ B)
    (x : EuclideanSpace ℝ ι) (w : Wiener.WienerPath ι) :
    Tendsto (fun t : ℝ => (f (gradientDiffusionPath Ψ hΨ K hess x w t.toNNReal) -
      f (x + (w t.toNNReal - w 0))) / t) (𝓝[>] 0) (𝓝 (-⟪∇ f x, ∇ Ψ x⟫_ℝ)) := by
  let X (s : ℝ) := gradientDiffusionPath Ψ hΨ K hess x w s.toNNReal
  let Y (s : ℝ) := x + (w s.toNNReal - w 0)
  let I (t : ℝ) := ∫ s in 0..t, -∇ Ψ (X s)
  let A := fderiv ℝ f x
  have hX : Continuous X :=
    (gradientDiffusionPath Ψ hΨ K hess x w).continuous.comp continuous_real_toNNReal
  have hY : Continuous Y :=
    continuous_const.add ((w.continuous.comp continuous_real_toNNReal).sub continuous_const)
  have hX₀ : X 0 = x := by
    dsimp only [X]
    rw [Real.toNNReal_zero, gradientDiffusionPath_apply]
    simp
  have hY₀ : Y 0 = x := by simp [Y]
  have hdiff (t : ℝ) (ht : 0 ≤ t) : X t - Y t = I t := by
    change gradientDiffusionPath Ψ hΨ K hess x w t.toNNReal - Y t = _
    rw [gradientDiffusionPath_apply, Real.coe_toNNReal _ ht, show I t =
      -(∫ s in 0..t, ∇ Ψ (X s)) from intervalIntegral.integral_neg]
    dsimp only [Y]
    abel
  have hI : HasDerivAt I (-∇ Ψ x) 0 := by
    have hc : Continuous (fun s => -∇ Ψ (X s)) :=
      ((Energy.contDiff_gradient hΨ (m := 0) (by simp)).continuous.comp hX).neg
    simpa only [hX₀] using intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 0) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hlin : Tendsto (fun t : ℝ => A (t⁻¹ • I t)) (𝓝[>] 0) (𝓝 (-⟪∇ f x, ∇ Ψ x⟫_ℝ)) := by
    have hi₀ : I 0 = 0 := intervalIntegral.integral_same
    have hi := hI.tendsto_slope_zero_right
    simp only [zero_add, hi₀, sub_zero] at hi
    have h := (A.continuous.tendsto (-∇ Ψ x)).comp hi
    simpa only [Function.comp_def, A, map_neg, ← inner_gradient_left] using h
  have hp : Tendsto (fun t => (X t, Y t)) (𝓝[>] 0) (𝓝 (x, x)) := by
    have h := (hX.prodMk hY).tendsto (0 : ℝ)
    rw [hX₀, hY₀] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hO : (fun t => X t - Y t) =O[𝓝[>] 0] (fun t : ℝ => t) := by
    apply IsBigO.of_bound B
    filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with t ht
    have ht₀ : 0 < t := ht
    rw [hdiff t ht₀.le, Real.norm_of_nonneg ht₀.le]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (f := fun s => -∇ Ψ (X s)) (fun s _ => by
        rw [norm_neg]
        exact hB (X s))
    simpa only [sub_zero, abs_of_nonneg ht₀.le] using hh
  have ho : (fun t => f (X t) - f (Y t) - A (X t - Y t)) =o[𝓝[>] 0] (fun t : ℝ => t) :=
    ((hf.hasStrictFDerivAt (by simp)).isLittleO.comp_tendsto hp).trans_isBigO hO
  have hlim := ho.tendsto_div_nhds_zero.add hlin
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  · filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with t ht
    rw [map_smul, smul_eq_mul, ← hdiff t (show 0 ≤ t from (show 0 < t from ht).le)]
    dsimp only [X, Y]
    ring

private theorem brownianDrift_quotient {f a : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (ha : Continuous a) (hac : HasCompactSupport a)
    {B : ℝ} (hB : ∀ x, ‖∇ Ψ x‖ ≤ B) :
    Tendsto (fun t : ℝ => ∫ x, a x * ∫ w,
      (f (gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) t.toNNReal) -
        f (x + ((Real.sqrt 2 • w) t.toNNReal - (Real.sqrt 2 • w) 0))) / t ∂Wiener.wienerMeasure ι)
      (𝓝[>] 0) (𝓝 (∫ x, a x * -⟪∇ f x, ∇ Ψ x⟫_ℝ)) := by
  obtain ⟨L, hL⟩ := hf.grad_bounded
  let L' : ℝ≥0 := ⟨L, (norm_nonneg _).trans (hL 0)⟩
  have hLip := semigroupC1b_lipschitzWith_of_gradient hf.contDiff (L := L') hL
  let q (t : ℝ) (x : EuclideanSpace ℝ ι) (w : Wiener.WienerPath ι) :=
    (f (gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) t.toNNReal) -
        f (x + ((Real.sqrt 2 • w) t.toNNReal - (Real.sqrt 2 • w) 0))) / t
  have hq (t : ℝ) : Continuous (Function.uncurry (q t)) := by
    have hX : Continuous (fun p : EuclideanSpace ℝ ι × Wiener.WienerPath ι =>
        gradientDiffusionPath Ψ hΨ K hess p.1 (Real.sqrt 2 • p.2) t.toNNReal) :=
      (continuous_gradientDiffusionPath_eval Ψ hΨ K hess t.toNNReal).comp
        (f := fun p : EuclideanSpace ℝ ι × Wiener.WienerPath ι => (p.1, Real.sqrt 2 • p.2))
        (continuous_fst.prodMk ((continuous_const_smul _).comp continuous_snd))
    have hw (s : ℝ≥0) : Continuous (fun w : Wiener.WienerPath ι => (Real.sqrt 2 • w) s) :=
      (continuous_eval_const s).comp (continuous_const_smul _)
    exact ((hf.contDiff.continuous.comp hX).sub (hf.contDiff.continuous.comp
      (continuous_fst.add (((hw _).comp continuous_snd).sub ((hw _).comp continuous_snd))))).div_const _
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖a x‖ * ((L' : ℝ) * B))
    (Eventually.of_forall fun t => (ha.measurable.mul
      (hq t).stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable)
    ?_ ((ha.norm.integrable_of_hasCompactSupport hac.norm).mul_const _) (ae_of_all _ fun x => ?_)
  · filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with t ht
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := Wiener.wienerMeasure ι)
          (ae_of_all _ fun w => driftDifference_norm Ψ hΨ K hess hLip hB x (Real.sqrt 2 • w) ht))
  · apply Tendsto.const_mul
    have h := tendsto_integral_filter_of_dominated_convergence (μ := Wiener.wienerMeasure ι)
      (fun _ => (L' : ℝ) * B)
      (Eventually.of_forall fun t =>
        ((hq t).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with t ht
        exact ae_of_all _ fun w => driftDifference_norm Ψ hΨ K hess hLip hB x (Real.sqrt 2 • w) ht)
      (integrable_const _) (ae_of_all _ fun w =>
        driftDifference_tendsto Ψ hΨ K hess hf.contDiff hB x (Real.sqrt 2 • w))
    simpa only [Function.comp_def, Function.uncurry, id_eq, q, integral_const, probReal_univ, one_smul] using h

private theorem brownianHeat_quotient {f a : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) :
    Tendsto (fun t : ℝ => ∫ x, a x * ∫ w,
      (f (x + ((Real.sqrt 2 • w) t.toNNReal - (Real.sqrt 2 • w) 0)) - f x) / t
        ∂Wiener.wienerMeasure ι)
      (𝓝[>] 0) (𝓝 (-(∫ x, ⟪∇ a x, ∇ f x⟫_ℝ))) := by
  let r (t : ℝ) := Real.sqrt (2 * t)
  have hc : Continuous r := Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
  have htend : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h₀ : r 0 = 0 := by simp [r]
      have h := hc.tendsto (0 : ℝ)
      rw [h₀] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with t ht
      exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (show 0 < t from ht))
  have h := ((semigroupGaussian_weak_difference ha hac hf).comp htend).const_mul 2
  rw [show (2 : ℝ) * (-(1 / 2 : ℝ) * ∫ x, ⟪∇ a x, ∇ f x⟫_ℝ) =
    -(∫ x, ⟪∇ a x, ∇ f x⟫_ℝ) by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with t ht
  have ht₀ : 0 < t := ht
  have hsq : r t ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have he (x : EuclideanSpace ℝ ι) :
      (∫ w, (f (x + ((Real.sqrt 2 • w) t.toNNReal - (Real.sqrt 2 • w) 0)) - f x) / t
          ∂Wiener.wienerMeasure ι) =
        (∫ z, (f (x + r t • z) - f x) / t ∂stdGaussian (EuclideanSpace ℝ ι)) := by
    let F (z : EuclideanSpace ℝ ι) := (f (x + z) - f x) / t
    have hF : Continuous F :=
      ((hf.contDiff.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).div_const _
    rw [← integral_map (continuous_const_smul (r t)).measurable.aemeasurable
      hF.aestronglyMeasurable]
    have hr : r t = Real.sqrt (2 * (t.toNNReal : ℝ)) := by rw [Real.coe_toNNReal _ ht₀.le]
    rw [hr, ← semigroupWiener_noise_law]
    have hmeas : Measurable (fun w : Wiener.WienerPath ι => Real.sqrt 2 • w t.toNNReal) :=
      ((continuous_const_smul (Real.sqrt 2)).comp (continuous_eval_const t.toNNReal)).measurable
    rw [integral_map hmeas.aemeasurable hF.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [Wiener.start_wienerMeasure ι] with w hw
    simp only [ContinuousMap.smul_apply, hw, smul_zero, sub_zero, F]
  let J (x : EuclideanSpace ℝ ι) :=
    ∫ z, f (x + r t • z) - f x ∂stdGaussian (EuclideanSpace ℝ ι)
  have he' (x : EuclideanSpace ℝ ι) :
      (∫ w, (f (x + ((Real.sqrt 2 • w) t.toNNReal - (Real.sqrt 2 • w) 0)) - f x) / t
        ∂Wiener.wienerMeasure ι) = J x * t⁻¹ := by
    rw [he x]
    simp only [div_eq_mul_inv, integral_mul_const, J]
  change 2 * ((∫ x, a x * J x) / r t ^ 2) = _
  simp_rw [he', ← mul_assoc, integral_mul_const, hsq]
  field_simp

/-- Initial right derivative against a compact `C¹` test and Lebesgue
measure. The first term comes from the Gaussian covariance and the second
from the average path drift. -/
theorem semigroupBrownian_weak_initial_derivative {f a : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a)
    {B : ℝ} (hB : ∀ x, ‖∇ Ψ x‖ ≤ B) :
    HasDerivWithinAt (fun t : ℝ => ∫ x, a x * gradientBrownianAverage Ψ hΨ K hess t.toNNReal f hf.gradientBrownian_integrable x)
      (-(∫ x, ⟪∇ a x, ∇ f x⟫_ℝ) + ∫ x, a x * -⟪∇ f x, ∇ Ψ x⟫_ℝ) (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have h := (brownianHeat_quotient hf ha hac).add
    (brownianDrift_quotient Ψ hΨ K hess hf ha.continuous hac hB)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with t ht
  let ν := Wiener.wienerMeasure ι
  let P := gradientBrownianAverage Ψ hΨ K hess t.toNNReal f hf.gradientBrownian_integrable
  let U (x : EuclideanSpace ℝ ι) (w : Wiener.WienerPath ι) :=
    f (gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) t.toNNReal)
  let V (x : EuclideanSpace ℝ ι) (w : Wiener.WienerPath ι) :=
    f (x + ((Real.sqrt 2 • w) t.toNNReal - (Real.sqrt 2 • w) 0))
  obtain ⟨C, hC⟩ := hf.bounded
  have hUc (x : EuclideanSpace ℝ ι) : Continuous (U x) :=
    hf.contDiff.continuous.comp ((continuous_gradientDiffusionPath_eval Ψ hΨ K hess _).comp
      (continuous_const.prodMk (continuous_const_smul _)))
  have hVc : Continuous (Function.uncurry V) := by
    have hw (s : ℝ≥0) : Continuous (fun w : Wiener.WienerPath ι => (Real.sqrt 2 • w) s) :=
      (continuous_eval_const s).comp (continuous_const_smul _)
    exact hf.contDiff.continuous.comp (continuous_fst.add
      (((hw _).comp continuous_snd).sub ((hw _).comp continuous_snd)))
  have hUi (x : EuclideanSpace ℝ ι) : Integrable (U x) ν :=
    semigroupIntegrableOfBound (hUc x).measurable (fun _ => hC _)
  have hVi (x : EuclideanSpace ℝ ι) : Integrable (V x) ν :=
    semigroupIntegrableOfBound (hVc.comp (continuous_const.prodMk continuous_id)).measurable
      (fun _ => hC _)
  have hfP := gradientBrownianAverage_c1b Ψ hΨ K hess hf t.toNNReal
  have hiP : Integrable (fun x => a x * P x) :=
    (ha.continuous.mul hfP.contDiff.continuous).integrable_of_hasCompactSupport hac.mul_right
  have hif : Integrable (fun x => a x * f x) :=
    (ha.continuous.mul hf.contDiff.continuous).integrable_of_hasCompactSupport hac.mul_right
  have hViM : Integrable (fun x => a x * ∫ w, V x w ∂ν) := by
    have hm := (hVc.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
    refine ((ha.continuous.norm.integrable_of_hasCompactSupport hac.norm).mul_const C).mono'
      (ha.continuous.measurable.mul hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := ν) (f := V x) (ae_of_all _ fun _ => hC _)))
      (norm_nonneg _)
  have hconst (x : EuclideanSpace ℝ ι) : (∫ _ : Wiener.WienerPath ι, f x ∂ν) = f x := by simp [ν]
  change ((∫ x, a x * ∫ w, (V x w - f x) / t ∂ν) +
      (∫ x, a x * ∫ w, (U x w - V x w) / t ∂ν)) = _
  rw [slope_def_field, sub_zero, Real.toNNReal_zero,
    gradientBrownianAverage_zero Ψ hΨ K hess hf.contDiff.continuous.measurable hf.gradientBrownian_integrable]
  have hP (x : EuclideanSpace ℝ ι) : (∫ w, U x w ∂ν) = P x :=
    (gradientBrownianAverage_of_path Ψ hΨ K hess hf.contDiff.continuous.measurable _ hf.gradientBrownian_integrable _).symm
  have hvf (x : EuclideanSpace ℝ ι) :
      (∫ w, (V x w - f x) / t ∂ν) = ((∫ w, V x w ∂ν) - f x) * t⁻¹ := by
    simp only [div_eq_mul_inv, integral_mul_const, integral_sub (hVi x) (integrable_const _), hconst]
  have huv (x : EuclideanSpace ℝ ι) :
      (∫ w, (U x w - V x w) / t ∂ν) = (P x - ∫ w, V x w ∂ν) * t⁻¹ := by
    simp only [div_eq_mul_inv, integral_mul_const, integral_sub (hUi x) (hVi x), hP]
  simp_rw [hvf, huv, ← mul_assoc, mul_sub]
  rw [integral_mul_const, integral_mul_const, integral_sub hViM hif, integral_sub hiP hViM]
  ring

end Phi44Eps.Proofs.Reversible.Flow
