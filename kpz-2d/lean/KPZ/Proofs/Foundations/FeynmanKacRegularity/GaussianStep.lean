module

public import KPZ.Proofs.Foundations.FeynmanKacRegularity.GaussianMoments
import KPZ.Proofs.Foundations.FeynmanKacRegularity.ShortTime
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The free joining step at the terminal point

The joining mean differs from the terminal point by order `h`, and the
joining variance is asymptotic to `h`. Taylor expansion in the Gaussian
displacement yields the terminal Laplacian.
-/

open Filter MeasureTheory Set Asymptotics Laplacian
open scoped ContDiff ENNReal Topology

namespace KPZ.Foundations.FeynmanKacRegularity

variable {n : ℕ}

private noncomputable def scale (t h : ℝ) : ℝ :=
  Real.sqrt (t * h / (t + h))

private noncomputable def centered (t h : ℝ) (y g : Config n) : Config n :=
  y + scale t h • g

private theorem scale_pos {t h : ℝ} (ht : 0 < t) (hh : 0 < h) : 0 < scale t h := by
  unfold scale
  positivity

private theorem scale_sq {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    scale t h ^ 2 = t * h / (t + h) :=
  Real.sq_sqrt (by positivity)

private theorem scale_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (scale t) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun h => t * h / (t + h)) 0 :=
    (continuous_const.mul continuous_id).continuousAt.div
      (continuous_const.add continuous_id).continuousAt (by simpa using ht.ne')
  have H := (Real.continuous_sqrt.continuousAt.comp hc).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  change Tendsto (scale t) _ (𝓝 (Real.sqrt (t * 0 / (t + 0)))) at H
  rwa [mul_zero, zero_div, Real.sqrt_zero] at H

private theorem centered_tendsto {t : ℝ} (ht : 0 < t) (y g : Config n) :
    Tendsto (fun h => centered t h y g) (𝓝[>] 0) (𝓝 y) := by
  have H := (tendsto_const_nhds (x := y)).add
    ((scale_tendsto ht).smul (tendsto_const_nhds (x := g)))
  change Tendsto (fun h => centered t h y g) _ (𝓝 (y + (0 : ℝ) • g)) at H
  rwa [zero_smul, add_zero] at H

private theorem scalar_line_deriv {f : Config n → ℝ} (hf : Differentiable ℝ f)
    (y g : Config n) (u : ℝ) :
    HasDerivAt (fun v => f (y + v • g)) (fderiv ℝ f (y + u • g) g) u := by
  have h : HasDerivAt (fun v : ℝ => y + v • g) g u := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id u).smul_const g).const_add y
  exact (hf _).hasFDerivAt.comp_hasDerivAt u h

private theorem scalar_line_second {f : Config n → ℝ} (hf : ContDiff ℝ 2 f)
    (y g : Config n) (u : ℝ) :
    iteratedDeriv 2 (fun v : ℝ => f (y + v • g)) u =
      iteratedFDeriv ℝ 2 f (y + u • g) ![g, g] := by
  change iteratedDeriv (1 + 1) (fun v => f (y + v • g)) u = _
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (fun v : ℝ => f (y + v • g)) = fun v => fderiv ℝ f (y + v • g) g :=
    funext fun v => (scalar_line_deriv (hf.differentiable (by simp)) y g v).deriv
  rw [he]
  rw [iteratedFDeriv_two_apply]
  have h : HasDerivAt (fun v : ℝ => y + v • g) g u := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id u).smul_const g).const_add y
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable one_ne_zero
  have h' := (hDf _).hasFDerivAt.comp_hasDerivAt u h
  exact ((ContinuousLinearMap.apply ℝ ℝ g).hasFDerivAt.comp_hasDerivAt u h').deriv

private theorem scalar_line_smooth {f : Config n → ℝ} (hf : ContDiff ℝ 2 f)
    (y g : Config n) : ContDiff ℝ 2 (fun v : ℝ => f (y + v • g)) :=
  hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private theorem line_remainder_bound {f : Config n → ℝ} (hf : ContDiff ℝ 2 f)
    {D : ℝ} (hD : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ D) (y g : Config n) {u : ℝ} (hu : 0 < u) :
    ‖f (y + u • g) - f y - u * fderiv ℝ f y g‖ ≤ D * ‖g‖ ^ 2 * u ^ 2 := by
  let F (v : ℝ) := f (y + v • g)
  have hc : ContDiff ℝ 2 F := scalar_line_smooth hf y g
  have huDiff : UniqueDiffOn ℝ (Icc 0 u) := uniqueDiffOn_Icc hu
  have hd (v : ℝ) (hv : v ∈ Icc 0 u) :
      ‖iteratedDerivWithin (1 + 1) F (Icc 0 u) v‖ ≤ D * ‖g‖ ^ 2 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huDiff hc.contDiffAt hv, scalar_line_second hf]
    refine ((iteratedFDeriv ℝ 2 f (y + v • g)).le_opNorm _).trans ?_
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      ← pow_two] using mul_le_mul_of_nonneg_right (hD (y + v • g)) (sq_nonneg ‖g‖)
  have h := taylor_mean_remainder_bound (n := 1) (f := F) hu.le
    hc.contDiffOn (right_mem_Icc.mpr hu.le) hd
  have h0 : derivWithin F (Icc 0 u) 0 = fderiv ℝ f y g := by
    have H := (scalar_line_deriv (hf.differentiable (by simp)) y g 0).hasDerivWithinAt (s := Icc 0 u)
    simpa only [zero_smul, add_zero] using H.derivWithin (huDiff 0 (left_mem_Icc.mpr hu.le))
  rw [taylorWithinEval_succ F 0, taylor_within_zero_eval, iteratedDerivWithin_one, h0] at h
  norm_num [smul_eq_mul] at h
  simpa only [F, zero_smul, add_zero, sub_sub, Real.norm_eq_abs] using h

private theorem line_remainder_tendsto {f : Config n → ℝ} (hf : ContDiff ℝ 2 f)
    (y g : Config n) :
    Tendsto (fun u : ℝ => (f (y + u • g) - f y - u * fderiv ℝ f y g) / u ^ 2)
      (𝓝[>] 0) (𝓝 (iteratedFDeriv ℝ 2 f y ![g, g] / 2)) := by
  let F (u : ℝ) := f (y + u • g)
  have hc : ContDiff ℝ 2 F := scalar_line_smooth hf y g
  have h0 : F 0 = f y := by simp [F]
  have h1 : deriv F 0 = fderiv ℝ f y g := by
    simpa only [zero_smul, add_zero] using (scalar_line_deriv (hf.differentiable (by simp)) y g 0).deriv
  have h2 : iteratedDeriv 2 F 0 = iteratedFDeriv ℝ 2 f y ![g, g] := by
    simpa only [zero_smul, add_zero] using scalar_line_second hf y g 0
  have h := (Real.taylor_tendsto (n := 2) (x₀ := 0) (f := F)
    convex_univ (mem_univ _) hc.contDiffOn).mono_left (nhdsWithin_mono _ (subset_univ (Ioi 0)))
  have hr (u : ℝ) : taylorWithinEval F 2 univ 0 u =
      f y + u * fderiv ℝ f y g + (u ^ 2 / 2) * iteratedFDeriv ℝ 2 f y ![g, g] := by
    rw [taylorWithinEval_succ F 1, taylorWithinEval_succ F 0, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_one, h0, h1, h2, smul_eq_mul,
      div_eq_mul_inv, mul_comm (1 / 2 : ℝ)]
  simp only [hr, sub_zero] at h
  have h' := h.add (tendsto_const_nhds (x := iteratedFDeriv ℝ 2 f y ![g, g] / 2))
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  change _ = (F u - f y - u * fderiv ℝ f y g) / u ^ 2
  have hne : u ≠ 0 := ne_of_gt hu
  field_simp
  ring

private theorem centered_quotient_tendsto {f : Config n → ℝ} (hf : ContDiff ℝ 2 f)
    {t : ℝ} (ht : 0 < t) (y g : Config n) :
    Tendsto (fun h => (f (centered t h y g) - f y - scale t h * fderiv ℝ f y g) / h)
      (𝓝[>] 0) (𝓝 (iteratedFDeriv ℝ 2 f y ![g, g] / 2)) := by
  have hu : Tendsto (scale t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scale_tendsto ht, by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
      exact scale_pos ht hh⟩
  have hv : Tendsto (fun h => t / (t + h)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun h => t / (t + h)) 0 :=
      continuousAt_const.div (continuous_const.add continuous_id).continuousAt (by simpa using ht.ne')
    simpa only [add_zero, div_self ht.ne'] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have H := ((line_remainder_tendsto hf y g).comp hu).mul hv
  rw [mul_one] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
  have hs := scale_sq ht hh
  have hne : h ≠ 0 := ne_of_gt hh
  have hsne := (scale_pos ht hh).ne'
  change ((f (centered t h y g) - f y - scale t h * fderiv ℝ f y g) / scale t h ^ 2) *
    (t / (t + h)) = _
  rw [show t / (t + h) = scale t h ^ 2 / h by rw [hs]; field_simp]
  field_simp

private theorem drift_quotient_tendsto {f : Config n → ℝ} (hf : ContDiff ℝ 2 f)
    {t : ℝ} (ht : 0 < t) (x y g : Config n) :
    Tendsto (fun h => (f (joining t h x y g) - f (centered t h y g)) / h)
      (𝓝[>] 0) (𝓝 (t⁻¹ * fderiv ℝ f y (x - y))) := by
  let d := x - y
  let a (h : ℝ) := joining t h x y g
  let b (h : ℝ) := centered t h y g
  let L := fderiv ℝ f y
  have hab (h : ℝ) (hh : 0 < h) : a h - b h = (h / (t + h)) • d := by
    dsimp only [a, b, centered, scale, d]
    rw [joining_eq _ _ (by positivity)]
    abel
  have hg : (fun h => a h - b h) =O[𝓝[>] 0] (fun h : ℝ => h) := by
    apply IsBigO.of_bound (‖d‖ / t)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
    have hh₀ : 0 < h := hh
    rw [hab h hh, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs h,
      abs_of_pos hh₀, abs_of_nonneg (by positivity : 0 ≤ h / (t + h))]
    calc
      _ ≤ h / t * ‖d‖ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hh₀.le ht (le_add_of_nonneg_right hh₀.le)) (norm_nonneg _)
      _ = _ := by ring
  have hstrict : HasStrictFDerivAt f L y := hf.hasStrictFDerivAt (by simp)
  have he := ((hstrict.isLittleO.comp_tendsto
    ((tendsto_joining ht x y g).prodMk_nhds (centered_tendsto ht y g))).trans_isBigO hg).tendsto_div_nhds_zero
  have hL : Tendsto (fun h => L (a h - b h) / h) (𝓝[>] 0) (𝓝 (t⁻¹ * L d)) := by
    have hc : ContinuousAt (fun h : ℝ => (t + h)⁻¹ * L d) 0 :=
      ((continuous_const.add continuous_id).continuousAt.inv₀ (by simpa using ht.ne')).mul continuousAt_const
    have hc' : Tendsto (fun h : ℝ => (t + h)⁻¹ * L d) (𝓝[>] 0) (𝓝 (t⁻¹ * L d)) := by
      simpa only [add_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine hc'.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
    rw [hab h hh, map_smul, smul_eq_mul]
    have hne : h ≠ 0 := ne_of_gt hh
    field_simp
  have H := he.add hL
  rw [zero_add] at H
  refine H.congr' (Eventually.of_forall fun h => ?_)
  change (f (a h) - f (b h) - L (a h - b h)) / h + L (a h - b h) / h = _
  rw [← add_div, sub_add_cancel]

public theorem joining_free_step {f : Config n → ℝ} (hf : ContDiff ℝ 2 f)
    {D₀ D₁ D₂ : ℝ} (h₀ : ∀ z, ‖f z‖ ≤ D₀) (h₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ D₁)
    (h₂ : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ D₂)
    {t : ℝ} (ht : 0 < t) (x y : Config n) :
    Tendsto (fun h => ((∫ g, f (joining t h x y g) ∂gaussianLaw n) - f y) / h)
      (𝓝[>] 0)
      (𝓝 ((∑ i, Δ (fun z : Plane => f (Function.update y i z)) (y i)) / 2 +
        t⁻¹ * fderiv ℝ f y (x - y))) := by
  let L := fderiv ℝ f y
  let R (h : ℝ) (g : Config n) :=
    (f (joining t h x y g) - f y - scale t h * L g) / h
  have hc (h : ℝ) : Continuous (R h) := by
    unfold R joining
    fun_prop
  have hlim (g : Config n) : Tendsto (fun h => R h g) (𝓝[>] 0)
      (𝓝 (iteratedFDeriv ℝ 2 f y ![g, g] / 2 + t⁻¹ * L (x - y))) := by
    refine ((centered_quotient_tendsto hf ht y g).add
      (drift_quotient_tendsto hf ht x y g)).congr' (Eventually.of_forall fun h => ?_)
    unfold R L
    rw [← add_div]
    congr 1
    ring
  have hb (h : ℝ) (hh : 0 < h) (g : Config n) :
      ‖R h g‖ ≤ D₂ * ‖g‖ ^ 2 + D₁ * (‖x - y‖ / t) := by
    dsimp only [R]
    rw [norm_div, Real.norm_eq_abs h, abs_of_pos hh, div_le_iff₀ hh]
    have hs : scale t h ^ 2 ≤ h := by
      rw [scale_sq ht hh, div_le_iff₀ (by positivity)]
      nlinarith
    have hD₂ := (norm_nonneg _).trans (h₂ y)
    have hD₁ := (norm_nonneg _).trans (h₁ y)
    have hl := line_remainder_bound hf h₂ y g (scale_pos ht hh)
    have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ => hf.differentiable (by simp) z) (fun z _ => h₁ z) convex_univ
      (mem_univ (centered t h y g)) (mem_univ (joining t h x y g))
    have hj : joining t h x y g - centered t h y g = (h / (t + h)) • (x - y) := by
      rw [joining_eq _ _ (by positivity), centered, scale]
      abel
    rw [hj, norm_smul, Real.norm_eq_abs (h / (t + h)),
      abs_of_nonneg (by positivity : 0 ≤ h / (t + h))] at hd
    have hdiv : h / (t + h) ≤ h / t :=
      div_le_div_of_nonneg_left hh.le ht (le_add_of_nonneg_right hh.le)
    have he : f (joining t h x y g) - f y - scale t h * L g =
        (f (centered t h y g) - f y - scale t h * L g) +
          (f (joining t h x y g) - f (centered t h y g)) := by ring
    rw [he]
    calc
      _ ≤ ‖f (centered t h y g) - f y - scale t h * L g‖ +
          ‖f (joining t h x y g) - f (centered t h y g)‖ := norm_add_le _ _
      _ ≤ D₂ * ‖g‖ ^ 2 * h + D₁ * (h / t * ‖x - y‖) :=
        add_le_add (hl.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
          (hd.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)) hD₁))
      _ = _ := by ring
  have hi : Integrable (fun g : Config n => D₂ * ‖g‖ ^ 2 + D₁ * (‖x - y‖ / t)) (gaussianLaw n) :=
    ((integrable_gaussian_norm_sq n).const_mul D₂).add (integrable_const _)
  have hdom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ g ∂gaussianLaw n,
      ‖R h g‖ ≤ D₂ * ‖g‖ ^ 2 + D₁ * (‖x - y‖ / t) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
    exact ae_of_all _ (hb h hh)
  have H := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun h => (hc h).aestronglyMeasurable) hdom hi (ae_of_all _ hlim)
  have hessInt : Integrable (fun g : Config n => iteratedFDeriv ℝ 2 f y ![g, g]) (gaussianLaw n) := by
    refine (((integrable_gaussian_norm_sq n).const_mul D₂)).mono' ?_ (ae_of_all _ fun g => ?_)
    · have hcont : Continuous (fun g : Config n => ![g, g]) :=
        continuous_pi fun i => by fin_cases i <;> exact continuous_id
      exact ((map_continuous (iteratedFDeriv ℝ 2 f y)).comp hcont).aestronglyMeasurable
    · simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        ← pow_two] using ((iteratedFDeriv ℝ 2 f y).le_opNorm ![g, g]).trans
          (mul_le_mul_of_nonneg_right (h₂ y) (by positivity))
  rw [integral_add (hessInt.div_const _) (integrable_const _), integral_div,
    integral_gaussian_hessian hf, integral_const, probReal_univ, one_smul] at H
  refine H.congr' (Eventually.of_forall fun h => ?_)
  have hfI : Integrable (fun g => f (joining t h x y g)) (gaussianLaw n) := by
    refine Integrable.of_bound ((hf.continuous.comp ?_)).aestronglyMeasurable D₀ (ae_of_all _ fun _ => h₀ _)
    unfold joining
    fun_prop
  have hLI : Integrable (fun g => L g) (gaussianLaw n) :=
    ((integrable_gaussian_norm n).const_mul ‖L‖).mono' L.continuous.aestronglyMeasurable
      (ae_of_all _ fun g => L.le_opNorm g)
  dsimp only [R]
  have he : (∫ g, f (joining t h x y g) - f y - scale t h * L g ∂gaussianLaw n) =
      (∫ g, f (joining t h x y g) - f y ∂gaussianLaw n) -
        ∫ g, scale t h * L g ∂gaussianLaw n :=
    integral_sub (hfI.sub (integrable_const (f y))) (hLI.const_mul (scale t h))
  have he' : (∫ g, f (joining t h x y g) - f y ∂gaussianLaw n) =
      (∫ g, f (joining t h x y g) ∂gaussianLaw n) - ∫ _ : Config n, f y ∂gaussianLaw n :=
    integral_sub hfI (integrable_const (f y))
  rw [integral_div, he, he', integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_gaussian_linear, mul_zero, sub_zero]

end KPZ.Foundations.FeynmanKacRegularity
