module

public import KPZ.Proofs.Foundations.FormBound.SplitStep
import KPZ.Proofs.Foundations.FormBound.Free
import KPZ.Proofs.Foundations.FormBound.ParticleStep
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The weighted half-step estimate on measurable inputs

Smooth compact tests approximate the real (L²) representative. Each fixed
kernel section is in (L²), so the real heat averages converge pointwise,
and Fatou's lemma passes the weighted estimate to the limit. The drift is a
translation in the input variable.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.FormBound

private theorem toLp_real_inner {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hxf hxg
  simp only [hxf, hxg, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem integral_sq_eq_toLp_norm_sq {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toLp_real_inner hf hf]
  simp only [pow_two]

private theorem planar_heat_sq_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : Plane => heatKernel s y ^ 2) := by
  have hb : 0 < ((s⁻¹ : ℝ) : ℂ).re := by
    simpa only [Complex.ofReal_re] using inv_pos.mpr hs
  have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Plane)).re
  have hr : Integrable (fun y : Plane => Real.exp (-(s⁻¹ * ‖y‖ ^ 2))) := by
    simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, RCLike.re_eq_complex_re, Complex.exp_ofReal_re, neg_mul] using hg
  convert hr.const_mul ((2 * Real.pi * s)⁻¹ ^ 2) using 1
  funext y
  rw [heatKernel, mul_pow, ← Real.exp_nat_mul]
  congr 2
  field_simp
  ring

private noncomputable def realDensity {n : ℕ} (s : ℝ) (x y : Fin n → Plane) : ℝ :=
  ∏ i, heatKernel s (y i - x i)

private theorem measurable_realDensity {n : ℕ} (s : ℝ) :
    Measurable (Function.uncurry (realDensity (n := n) s)) := by
  unfold Function.uncurry realDensity heatKernel
  fun_prop

private theorem realDensity_nonneg {n : ℕ} {s : ℝ} (hs : 0 < s) (x y : Fin n → Plane) :
    0 ≤ realDensity s x y := by
  unfold realDensity heatKernel
  positivity

private theorem memLp_realDensity {n : ℕ} {s : ℝ} (hs : 0 < s) (x : Fin n → Plane) :
    MemLp (realDensity s x) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    ((measurable_realDensity s).comp measurable_prodMk_left).aestronglyMeasurable).2 ?_
  have hi := Integrable.fintype_prod (fun i => (planar_heat_sq_integrable hs).comp_sub_right (x i))
  refine hi.congr (ae_of_all _ fun y => ?_)
  exact Finset.prod_pow _ _ _

private theorem ofReal_realDensity {n : ℕ} {s : ℝ} (hs : 0 < s) (x y : Fin n → Plane) :
    ENNReal.ofReal (realDensity s x y) = freeDensity 0 s x y := by
  rw [realDensity, ENNReal.ofReal_prod_of_nonneg]
  · simp only [freeDensity, Pi.zero_apply, smul_zero, sub_zero]
  · intro i _
    unfold heatKernel
    positivity

private theorem heat_output_sq_integrable {n : ℕ} {s : ℝ} (hs : 0 < s)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume) :
    Integrable (fun x => (∫ y, realDensity s x y * f y) ^ 2) := by
  let u (x : Fin n → Plane) := ∫ y, realDensity s x y * f y
  let F (y : Fin n → Plane) := ENNReal.ofReal |f y|
  have hF : Measurable F := hf.norm.ennreal_ofReal
  have hu : Measurable u :=
    ((measurable_realDensity s).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨(hu.pow_const 2).aestronglyMeasurable, ?_⟩
  have hn : ∀ x, ‖u x ^ 2‖ₑ ≤ freeAction 0 s F x ^ 2 := by
    intro x
    have hi : Integrable (fun y => realDensity s x y * |f y|) :=
      memLp_one_iff_integrable.mp ((memLp_realDensity hs x).fun_mul hf₂.norm)
    have hnorm : |u x| ≤ ∫ y, realDensity s x y * |f y| := by
      simpa only [u, Real.norm_eq_abs, abs_mul, abs_of_nonneg (realDensity_nonneg hs x _)]
        using norm_integral_le_integral_norm (f := fun y => realDensity s x y * f y)
    have he : ENNReal.ofReal (∫ y, realDensity s x y * |f y|) = freeAction 0 s F x := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y =>
        mul_nonneg (realDensity_nonneg hs x y) (abs_nonneg _))]
      simp_rw [ENNReal.ofReal_mul (realDensity_nonneg hs x _), ofReal_realDensity hs]
      rfl
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (u x),
      ENNReal.ofReal_pow (abs_nonneg _), ← he]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hnorm) 2
  refine (lintegral_mono hn).trans_lt ((free_sq_lintegral_le 0 hs hF).trans_lt ?_)
  have hi := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf₂).hasFiniteIntegral
  simp only [hasFiniteIntegral_iff_enorm] at hi
  convert hi using 1
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_pow
    (abs_nonneg _), sq_abs]

private theorem real_half_step_weighted {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) {K Λ : ℝ} (hK : ∀ x, |V x| ≤ K) (hV₀ : ∀ x, 0 ≤ V x) (hΛ : 0 ≤ Λ)
    (hform : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, ∑ j : Fin 2,
          (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2)
    {t : ℝ} (ht : 0 < t) {f : (Fin n → Plane) → ℝ} (hf₂ : MemLp f 2 volume) :
    ∫⁻ x, ENNReal.ofReal ((1 + t * V x) * (∫ y, realDensity (t / 2) x y * f y) ^ 2) ≤
      ENNReal.ofReal ((1 + t * Λ) * ‖hf₂.toLp f‖ ^ 2) := by
  let E := Fin n → Plane
  let μ : Measure E := volume
  let x₀ := hf₂.toLp f
  let w (x : E) := 1 + t * V x
  let U (v : E → ℝ) (x : E) := ∫ y, realDensity (t / 2) x y * v y
  have hw : Measurable w := measurable_const.add (hV.const_mul t)
  have hw₀ (x : E) : 0 ≤ w x := add_nonneg zero_le_one (mul_nonneg ht.le (hV₀ x))
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hs : 0 < t / 2 := by positivity
  let S : Set (Lp ℝ 2 μ) := {v | ∃ ψ : E → ℝ, v =ᵐ[μ] ψ ∧
    HasCompactSupport ψ ∧ ContDiff ℝ (⊤ : ℕ∞) ψ}
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : Dense S := Lp.dense_hasCompactSupport_contDiff (μ := μ) ENNReal.ofNat_ne_top
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hd x₀)
  choose ψ hψeq hψs hψd using hv
  have hψm (j : ℕ) : Measurable (ψ j) := (hψd j).continuous.measurable
  have hψ₂ (j : ℕ) : MemLp (ψ j) 2 μ :=
    (hψd j).continuous.memLp_of_hasCompactSupport (hψs j)
  have hψLp (j : ℕ) : (hψ₂ j).toLp (ψ j) = v j :=
    Lp.ext ((hψ₂ j).coeFn_toLp.trans (hψeq j).symm)
  let A (j : ℕ) (x : E) := ENNReal.ofReal (w x * U (ψ j) x ^ 2)
  have hmeas (j : ℕ) : Measurable (A j) := by
    have hu : Measurable (U (ψ j)) :=
      ((measurable_realDensity (t / 2)).mul ((hψm j).comp measurable_snd)).stronglyMeasurable
        |>.integral_prod_right' |>.measurable
    exact (hw.mul (hu.pow_const 2)).ennreal_ofReal
  have hpoint (x : E) : Tendsto (fun j => A j x) atTop
      (𝓝 (ENNReal.ofReal (w x * U f x ^ 2))) := by
    have hk := memLp_realDensity hs x
    have hU : Tendsto (fun j => U (ψ j) x) atTop (𝓝 (U f x)) := by
      simpa only [U, ← toLp_real_inner hk (hψ₂ _), ← toLp_real_inner hk hf₂, hψLp] using
        (tendsto_const_nhds (x := hk.toLp (realDensity (t / 2) x))).inner hlim
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hU.pow 2).const_mul (w x))
  have hbound (j : ℕ) : ∫⁻ x, A j x ≤ ENNReal.ofReal ((1 + t * Λ) * ‖v j‖ ^ 2) := by
    have hi := heat_output_sq_integrable hs (hψm j) (hψ₂ j)
    change Integrable (fun x => U (ψ j) x ^ 2) at hi
    have hiV : Integrable (fun x => V x * U (ψ j) x ^ 2) := by
      refine (hi.const_mul K).mono' (hV.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (U (ψ j) x))]
        exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)
    have he (x : E) : w x * U (ψ j) x ^ 2 =
        U (ψ j) x ^ 2 + t * (V x * U (ψ j) x ^ 2) := by
      dsimp only [w]
      ring
    change (∫⁻ x, ENNReal.ofReal (w x * U (ψ j) x ^ 2)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (by simp_rw [he]; exact hi.add (hiV.const_mul t))
      (ae_of_all _ fun x => mul_nonneg (hw₀ x) (sq_nonneg _))]
    simp_rw [he]
    rw [integral_add hi (hiV.const_mul t), integral_const_mul, ← hψLp j,
      ← integral_sq_eq_toLp_norm_sq (hψ₂ j)]
    exact ENNReal.ofReal_le_ofReal (particle_half_step_weighted_sq hV hK hΛ hform
      (hψd j) (hψs j) ht)
  have hlim_bound : Tendsto (fun j => ENNReal.ofReal ((1 + t * Λ) * ‖v j‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((1 + t * Λ) * ‖x₀‖ ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hlim.norm.pow 2).const_mul _)
  calc
    _ = ∫⁻ x, liminf (fun j => A j x) atTop := lintegral_congr fun x => (hpoint x).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ x, A j x) atTop := lintegral_liminf_le hmeas
    _ ≤ _ := hlim_bound.liminf_eq ▸ Filter.liminf_le_liminf (Eventually.of_forall hbound)

private theorem freeAction_translate {n : ℕ} (α : Fin n → Plane) (s : ℝ)
    (g : (Fin n → Plane) → ℝ≥0∞) (x : Fin n → Plane) :
    freeAction α s g x = freeAction 0 s (fun y => g (y + s • α)) x := by
  unfold freeAction
  rw [← lintegral_add_right_eq_self (fun y => freeDensity α s x y * g y) (s • α)]
  refine lintegral_congr fun y => ?_
  congr 1
  unfold freeDensity
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, sub_zero]
  congr 2
  abel

/-- The weighted half-step estimate with a constant drift and a nonnegative measurable input. -/
public theorem weighted_free_half_step_sq {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) {K Λ : ℝ} (hK : ∀ x, |V x| ≤ K) (hV₀ : ∀ x, 0 ≤ V x) (hΛ : 0 ≤ Λ)
    (hform : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, ∑ j : Fin 2,
          (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2)
    (α : Fin n → Plane) {t : ℝ} (ht : 0 < t)
    {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (1 + t * V x) * freeAction α (t / 2) g x ^ 2 ≤
      ENNReal.ofReal (1 + t * Λ) * ∫⁻ x, g x ^ 2 := by
  let G (y : Fin n → Plane) := g (y + (t / 2) • α)
  have hG : Measurable G := hg.comp (measurable_id.add_const _)
  have hnorm : (∫⁻ y, G y ^ 2) = ∫⁻ y, g y ^ 2 :=
    lintegral_add_right_eq_self (fun y => g y ^ 2) ((t / 2) • α)
  simp_rw [freeAction_translate α (t / 2) g]
  rw [← hnorm]
  by_cases hfin : (∫⁻ y, G y ^ 2) = ⊤
  · rw [hfin, ENNReal.mul_top (by positivity)]
    exact le_top
  let f (y : Fin n → Plane) := (G y).toReal
  have hf : Measurable f := hG.ennreal_toReal
  have hfg : (fun y => ENNReal.ofReal (f y)) =ᵐ[volume] G := by
    filter_upwards [ae_lt_top (hG.pow_const 2) hfin] with y hy
    refine ENNReal.ofReal_toReal fun he => ?_
    simp [he] at hy
  have heq : (∫⁻ y, ENNReal.ofReal (f y ^ 2)) = ∫⁻ y, G y ^ 2 := by
    apply lintegral_congr_ae
    filter_upwards [hfg] with y hy
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, hy]
  have hi : Integrable (fun y => f y ^ 2) := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    simp only [hasFiniteIntegral_iff_enorm, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (f _)), heq]
    exact lt_top_iff_ne_top.mpr hfin
  have hf₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi
  have hs : 0 < t / 2 := by positivity
  have haction (x : Fin n → Plane) :
      freeAction 0 (t / 2) G x = ENNReal.ofReal (∫ y, realDensity (t / 2) x y * f y) := by
    have hij : Integrable (fun y => realDensity (t / 2) x y * f y) :=
      memLp_one_iff_integrable.mp ((memLp_realDensity hs x).fun_mul hf₂)
    rw [ofReal_integral_eq_lintegral_ofReal hij (ae_of_all _ fun y =>
      mul_nonneg (realDensity_nonneg hs x y) ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [hfg] with y hy
    rw [ENNReal.ofReal_mul (realDensity_nonneg hs x y), ofReal_realDensity hs, hy]
  have hw (x : Fin n → Plane) : 0 ≤ 1 + t * V x :=
    add_nonneg zero_le_one (mul_nonneg ht.le (hV₀ x))
  have hu (x : Fin n → Plane) : 0 ≤ ∫ y, realDensity (t / 2) x y * f y :=
    integral_nonneg fun y => mul_nonneg (realDensity_nonneg hs x y) ENNReal.toReal_nonneg
  change (∫⁻ x, ENNReal.ofReal (1 + t * V x) * freeAction 0 (t / 2) G x ^ 2) ≤ _
  simp_rw [haction, ← ENNReal.ofReal_pow (hu _), ← ENNReal.ofReal_mul (hw _)]
  rw [← heq, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    integral_sq_eq_toLp_norm_sq hf₂, ← ENNReal.ofReal_mul (by positivity)]
  exact real_half_step_weighted hV hK hV₀ hΛ hform ht hf₂

end KPZ.Foundations.FormBound
