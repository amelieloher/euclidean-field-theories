module

public import Phi44.Proofs.S9.Crit.GibbsKernel
public import Phi44.Proofs.S9.Crit.MixingExterior
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Spatial mixing at a unique tempered Gibbs state. The conditional local
means converge by the deterministic exterior version of Lemma 9.1. -/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology InnerProductSpace

namespace Phi44.Proofs

private theorem eq_dlr_integral {g m : ℝ} {μ : Measure Field} (hμ : IsGibbs g m 0 μ)
    (hd : DataGibbsIsProbability.Stmt) (hg : 0 < g) (U : Finset Site)
    {f : Field → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ η, ∫ x, f x ∂specification g m 0 U η ∂μ := by
  let K := criticalGibbsKernel g m 0 U
  let : IsProbabilityMeasure μ := hμ.1
  let : IsMarkovKernel K := ⟨fun η => by rw [criticalGibbsKernel_apply]; exact
    (dataSpecification_uniform g m 0 U η) ▸ ((hd g hg).1 (SiteData.uniform m 0) U η).1⟩
  have he : (K ∘ₖ Kernel.const Unit μ) () = μ := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact (critical_DLR_comp hμ U).symm
  have hi : Integrable f ((K ∘ₖ Kernel.const Unit μ) ()) := he.symm ▸ hf
  simpa only [he, Kernel.const_apply, criticalGibbsKernel_apply, K] using Kernel.integral_comp hi

private theorem integral_prod_bound {μ : Measure Field} {f g : Field → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have he : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply', conj_trivial]
  rw [← he, ← toReal_eLpNorm, ← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

private theorem shift_preserving {μ : Measure Field} (hμ : IsTranslationInvariant μ) (x : Site) :
    MeasurePreserving (shiftField x) μ μ := ⟨by unfold shiftField; fun_prop, hμ x⟩

private theorem outside_eventually (s U : Finset Site) :
    ∀ᶠ x in cofinite, ∀ i ∈ s, i + x ∉ U := by
  classical
  filter_upwards [(U.biUnion (fun j => s.image (j - ·))).eventually_cofinite_notMem] with x hx
  intro i hi hix
  exact hx (mem_biUnion.mpr ⟨i + x, hix, mem_image.mpr ⟨i, hi, by abel⟩⟩)

private theorem measurable_restrict (s : Finset Site) : Measurable (restrictTo s) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem covariance_bounded_first
    (hd : DataGibbsIsProbability.Stmt) (hmom : GibbsMoments.Stmt)
    {g m : ℝ} (hg : 0 < g) {μ : Measure Field}
    (hμ : IsTemperedGibbs g m 0 μ) (hu : ∃! γ, IsTemperedGibbs g m 0 γ)
    (hinv : IsTranslationInvariant μ)
    (s s' : Finset Site) (F : BoundedContinuousFunction (s → ℝ) ℝ) (G : (s' → ℝ) → ℝ)
    (hG : Measurable G) (hG₂ : MemLp (fun φ => G (restrictTo s' φ)) 2 μ) :
    Tendsto (fun x : Site =>
      (∫ φ, F (restrictTo s φ) * G (restrictTo s' (shiftField x φ)) ∂μ) -
      (∫ φ, F (restrictTo s φ) ∂μ) * ∫ φ, G (restrictTo s' (shiftField x φ)) ∂μ)
      cofinite (𝓝 0) := by
  let : IsProbabilityMeasure μ := hμ.1.1
  let f (φ : Field) := F (restrictTo s φ)
  let v (φ : Field) := G (restrictTo s' φ)
  let v' (x : Site) := v ∘ shiftField x
  let b := ∫ φ, f φ ∂μ
  let B (r : ℕ) (η : Field) := ∫ φ, f φ ∂specification g m 0 (box r) η
  let u (r : ℕ) (η : Field) := B r η - b
  have hfm : Measurable f := F.continuous.measurable.comp (measurable_restrict s)
  have hvm : Measurable v := hG.comp (measurable_restrict s')
  have hf₂ : MemLp f 2 μ := MemLp.of_bound hfm.aestronglyMeasurable ‖F‖
    (ae_of_all _ fun φ => F.norm_coe_le_norm (restrictTo s φ))
  have hv₂ (x : Site) : MemLp (v' x) 2 μ := hG₂.comp_measurePreserving (shift_preserving hinv x)
  have hvnorm (x : Site) : lpNorm (v' x) 2 μ = lpNorm v 2 μ := by
    have hvm : Measurable v := hG.comp (measurable_restrict s')
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hvm.aestronglyMeasurable (shift_preserving hinv x))
  have hB (r : ℕ) (η : Field) : ‖B r η‖ ≤ ‖F‖ := by
    have h := ((hd g hg).1 (SiteData.uniform m 0) (box r) η).1
    rw [dataSpecification_uniform] at h
    let : IsProbabilityMeasure (specification g m 0 (box r) η) := h
    simpa only [B, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const
        (ae_of_all (specification g m 0 (box r) η) fun φ => F.norm_coe_le_norm (restrictTo s φ)))
  have hbm (r : ℕ) : AEStronglyMeasurable (B r) μ := by
    let K := criticalGibbsKernel g m 0 (box r)
    let : IsMarkovKernel K := ⟨fun η => by
      rw [criticalGibbsKernel_apply, ← dataSpecification_uniform]
      exact ((hd g hg).1 (SiteData.uniform m 0) (box r) η).1⟩
    have hfi : Integrable f ((K ∘ₖ Kernel.const Unit μ) ()) := by
      rw [← Measure.comp_eq_comp_const_apply, ← critical_DLR_comp hμ.1]
      exact hf₂.integrable (by norm_num)
    have h := hfi.integral_comp
    simpa only [B, Kernel.const_apply, criticalGibbsKernel_apply, K] using h.aestronglyMeasurable
  have hu₂ (r : ℕ) : MemLp (u r) 2 μ := by
    apply MemLp.of_bound ((hbm r).sub aestronglyMeasurable_const) (‖F‖ + ‖b‖)
    exact ae_of_all _ fun η => (norm_sub_le _ _).trans (add_le_add_left (hB r η) ‖b‖)
  have hP : PolyBounded (fun z => F z) := by
    exact ⟨‖F‖, 0, fun z => by simpa only [pow_zero, mul_one, Real.norm_eq_abs] using F.norm_coe_le_norm z⟩
  have huconv : ∀ᵐ η ∂μ, Tendsto (fun r => u r η) atTop (𝓝 0) := by
    filter_upwards [critical_exterior_local_limit hmom hg hμ hu s F F.continuous hP] with η hη
    change Tendsto (fun r => B r η) atTop (𝓝 b) at hη
    simpa only [u, sub_self] using hη.sub_const b
  have hsquare : Tendsto (fun r => ∫ η, ‖u r η‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (F := fun r η => ‖u r η‖ ^ 2) (fun _ => (‖F‖ + ‖b‖) ^ 2)
      (Eventually.of_forall fun r =>
        ((hu₂ r).aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun η => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left (hB r η) ‖b‖)) _)
      (integrable_const _) (huconv.mono fun η hη => by simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using hη.norm.pow 2)
    simpa only [integral_zero] using hh
  have hulim : Tendsto (fun r => lpNorm (u r) 2 μ) atTop (𝓝 0) := by
    have he (r : ℕ) : lpNorm (u r) 2 μ = (∫ η, ‖u r η‖ ^ 2 ∂μ) ^ (2⁻¹ : ℝ) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (hu₂ r).aestronglyMeasurable]
      norm_num [Real.rpow_natCast]
    simpa only [he, Real.zero_rpow (by norm_num : (2⁻¹ : ℝ) ≠ 0)] using
      hsquare.rpow_const (p := (2⁻¹ : ℝ)) (Or.inr (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hvpos : 0 < lpNorm v 2 μ + 1 := add_pos_of_nonneg_of_pos lpNorm_nonneg zero_lt_one
  obtain ⟨r, hr⟩ := (hulim.eventually_lt_const (div_pos hε hvpos)).exists
  filter_upwards [outside_eventually s' (box r)] with x hx
  have he (η : Field) (z : box r → ℝ) : v' x (glue (box r) z η) = v' x η := by
    apply congrArg G
    funext i
    change glue (box r) z η ((i : Site) + x) = η ((i : Site) + x)
    exact dite_eq_right (hx i i.property)
  have hf' : Integrable (fun φ => f φ * v' x φ) μ := hf₂.integrable_mul (hv₂ x)
  have heD : (∫ φ, f φ * v' x φ ∂μ) = ∫ η, B r η * v' x η ∂μ := by
    rw [eq_dlr_integral hμ.1 hd hg (box r) hf']
    exact integral_congr_ae (ae_of_all _ fun η =>
      critical_specification_mul_exterior g m 0 (box r) η hfm
        (hvm.comp (shift_preserving hinv x).measurable) (he η))
  have hvi := (hv₂ x).integrable (by norm_num)
  change dist ((∫ φ, f φ * v' x φ ∂μ) - b * ∫ φ, v' x φ ∂μ) 0 < ε
  have hB₂ : MemLp (B r) 2 μ := MemLp.of_bound (hbm r) ‖F‖ (ae_of_all _ (hB r))
  have hi : Integrable (fun φ => B r φ * v' x φ) μ := hB₂.integrable_mul (hv₂ x)
  rw [heD, ← integral_const_mul, ← integral_sub hi (hvi.const_mul b), Real.dist_eq, sub_zero]
  have hb : (fun φ => B r φ * v' x φ - b * v' x φ) = fun φ => u r φ * v' x φ := by
    funext φ
    exact (sub_mul _ _ _).symm
  rw [hb]
  calc
    _ ≤ lpNorm (u r) 2 μ * lpNorm (v' x) 2 μ := integral_prod_bound (hu₂ r) (hv₂ x)
    _ ≤ lpNorm (u r) 2 μ * (lpNorm v 2 μ + 1) := by
      rw [hvnorm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) lpNorm_nonneg
    _ < ε := (lt_div_iff₀ (by positivity)).mp hr

/-- Spatial mixing follows from uniqueness and the finite-box compactness
with tempered exterior fields. -/
public theorem critical_mixing_of_unique
    (hd : DataGibbsIsProbability.Stmt) (hmom : GibbsMoments.Stmt)
    {g m : ℝ} (hg : 0 < g) {μ : Measure Field}
    (hμ : IsTemperedGibbs g m 0 μ) (hu : ∃! γ, IsTemperedGibbs g m 0 γ)
    (hinv : IsTranslationInvariant μ) : IsMixing μ := by
  let : IsProbabilityMeasure μ := hμ.1.1
  intro s s' F G hF hG hF₂ hG₂
  let f (φ : Field) := F (restrictTo s φ)
  let v (φ : Field) := G (restrictTo s' φ)
  let v' (x : Site) := v ∘ shiftField x
  let cov (f₀ : Field → ℝ) (x : Site) :=
    (∫ φ, f₀ φ * v' x φ ∂μ) - (∫ φ, f₀ φ ∂μ) * ∫ φ, v' x φ ∂μ
  let ν := μ.map (restrictTo s)
  have hmap := (measurable_restrict s).aemeasurable (μ := μ)
  have hFν : MemLp F 2 ν := (memLp_map_measure_iff hF.aestronglyMeasurable hmap).2 hF₂
  have hv₂ (x : Site) : MemLp (v' x) 2 μ := hG₂.comp_measurePreserving (shift_preserving hinv x)
  have hvnorm (x : Site) : lpNorm (v' x) 2 μ = lpNorm v 2 μ := by
    have hvm : Measurable v := hG.comp (measurable_restrict s')
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hvm.aestronglyMeasurable (shift_preserving hinv x))
  change Tendsto (cov f) cofinite (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4 * (lpNorm v 2 μ + 1))
  have hvpos : 0 < lpNorm v 2 μ + 1 := add_pos_of_nonneg_of_pos lpNorm_nonneg zero_lt_one
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hvpos)
  obtain ⟨H, hH, hHν⟩ := hFν.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr hδ)
  let f₀ (φ : Field) := H (restrictTo s φ)
  have h₀ : MemLp f₀ 2 μ := hHν.comp_of_map hmap
  have herr : lpNorm (f - f₀) 2 μ ≤ δ := by
    change lpNorm ((F - ⇑H) ∘ restrictTo s) 2 μ ≤ δ
    rw [← toReal_eLpNorm, ← eLpNorm_map_measure
      ((hF.sub H.continuous.measurable).aestronglyMeasurable (μ := ν)) hmap]
    simpa only [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
  have hsmall := Metric.tendsto_nhds.mp (covariance_bounded_first hd hmom hg hμ hu hinv s s' H G hG hG₂)
    (ε / 2) (by positivity)
  have hlin (x : Site) : cov f x - cov f₀ x = cov (f - f₀) x := by
    unfold cov
    simp_rw [Pi.sub_apply, sub_mul]
    have hi₁ : Integrable (fun φ => f φ * v' x φ) μ := hF₂.integrable_mul (hv₂ x)
    have hi₂ : Integrable (fun φ => f₀ φ * v' x φ) μ := h₀.integrable_mul (hv₂ x)
    have hi₃ : Integrable f μ := hF₂.integrable (by norm_num)
    rw [integral_sub hi₁ hi₂, integral_sub hi₃ (h₀.integrable (by norm_num))]
    ring
  have hmean {F : Field → ℝ} (hf : MemLp F 2 μ) : |∫ φ, F φ ∂μ| ≤ lpNorm F 2 μ := by
    have h := integral_prod_bound hf (memLp_const (1 : ℝ) : MemLp (fun _ : Field => (1 : ℝ)) 2 μ)
    have hnorm : lpNorm (fun _ : Field => (1 : ℝ)) 2 μ = 1 := by
      rw [lpNorm_const' (by norm_num) (by norm_num), probReal_univ, Real.one_rpow, norm_one, one_mul]
    simpa only [mul_one, hnorm] using h
  filter_upwards [hsmall] with x hx
  have hbound : |cov (f - f₀) x| ≤ 2 * lpNorm (f - f₀) 2 μ * lpNorm v 2 μ := by
    unfold cov
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hprod := integral_prod_bound (hF₂.sub h₀) (hv₂ x)
    have hh := mul_le_mul (hmean (hF₂.sub h₀)) (hmean (hv₂ x)) (abs_nonneg _) (lpNorm_nonneg)
    rw [hvnorm x] at hprod hh
    linarith only [hprod, hh]
  have hbound' : 2 * lpNorm (f - f₀) 2 μ * lpNorm v 2 μ ≤ ε / 2 := by
    calc
      _ ≤ 2 * δ * (lpNorm v 2 μ + 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left herr (by norm_num)) (le_add_of_nonneg_right zero_le_one)
          lpNorm_nonneg (by positivity)
      _ = _ := by
        dsimp only [δ]
        field_simp [hvpos.ne']
        ring
  change dist (cov f₀ x) 0 < ε / 2 at hx
  rw [Real.dist_eq, sub_zero] at hx ⊢
  have he : cov f x = cov (f - f₀) x + cov f₀ x := by rw [← hlin]; ring
  rw [he]
  exact (abs_add_le ..).trans_lt (by linarith only [hbound, hbound', hx])

end Phi44.Proofs
