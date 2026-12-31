module

public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Density
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Posterior and marginal for a Gaussian observation

Bayes' formula at paper line 1236 and the image potential in equation `e.Rmap`,
paper lines 284–285.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44.Proofs

private theorem realDensity_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d F : α → ℝ} (hd : Measurable d) (hd₀ : ∀ x, 0 ≤ d x) :
    Integrable F (μ.withDensity fun x => ENNReal.ofReal (d x)) ↔
      Integrable (fun x => d x * F x) μ := by
  rw [integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal (ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hd₀ _), smul_eq_mul]

private theorem realDensity_setIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : α → ℝ} (hd : Measurable d) (hd₀ : ∀ x, 0 ≤ d x) (F : α → ℝ)
    {s : Set α} (hs : MeasurableSet s) :
    ∫ x in s, F x ∂(μ.withDensity fun x => ENNReal.ofReal (d x)) =
      ∫ x in s, d x * F x ∂μ := by
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hs]
  simp only [ENNReal.toReal_ofReal (hd₀ _), smul_eq_mul]

private def observationShear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommGroup β] [MeasurableAdd₂ β] [MeasurableSub₂ β]
    (t : α → β) (ht : Measurable t) : (α × β) ≃ᵐ (α × β) where
  toFun p := (p.1, t p.1 + p.2)
  invFun p := (p.1, p.2 - t p.1)
  left_inv p := Prod.ext rfl (by dsimp; abel)
  right_inv p := Prod.ext rfl (by dsimp; abel)
  measurable_toFun := measurable_fst.prodMk ((ht.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (ht.comp measurable_fst))

private theorem observationShear_preserves {X Y : Type*} [Fintype X] [Fintype Y]
    (t : (X → ℝ) → (Y → ℝ)) (ht : Measurable t) :
    ((volume : Measure (X → ℝ)).prod (volume : Measure (Y → ℝ))).map
      (observationShear t ht) = volume.prod volume := by
  ext s hs
  let f : (X → ℝ) × (Y → ℝ) → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have he := (observationShear t ht).measurable
  simp_rw [← lintegral_indicator_one hs]
  change ∫⁻ z, f z ∂((volume.prod volume).map (observationShear t ht)) =
    ∫⁻ z, f z ∂(volume.prod volume)
  rw [lintegral_map hf he]
  change ∫⁻ z, (f ∘ observationShear t ht) z ∂(volume.prod volume) =
    ∫⁻ z, f z ∂(volume.prod volume)
  rw [lintegral_prod _ (hf.comp he).aemeasurable, lintegral_prod _ hf.aemeasurable]
  congr 1
  funext x
  exact (measurePreserving_add_left (volume : Measure (Y → ℝ)) (t x)).lintegral_comp
    (hf.comp measurable_prodMk_left)

public theorem observationPosterior : ObservationPosterior.Stmt := by
  intro X Y Ω _ _ _ P _ H T φ ξ hH hφ hξ hInd hPrior hNoise
  let t (x : X → ℝ) := T *ᵥ x
  let obs (ω : Ω) := t (φ ω) + ξ ω
  let V (x : X → ℝ) (y : Y → ℝ) := H x + 1 / 2 * ∑ i, (t x i - y i) ^ 2
  let q (x : X → ℝ) (y : Y → ℝ) := Real.exp (-V x y)
  let Z (y : Y → ℝ) := ∫ x, q x y
  let ν := (volume : Measure (X → ℝ)).prod (volume : Measure (Y → ℝ))
  have ht : Measurable t := by unfold t Matrix.mulVec dotProduct; fun_prop
  have ho : Measurable obs := (ht.comp hφ).add hξ
  have hV : Measurable (fun z : (X → ℝ) × (Y → ℝ) => V z.1 z.2) := by
    dsimp [V]
    fun_prop
  have hq : Measurable (fun z : (X → ℝ) × (Y → ℝ) => q z.1 z.2) :=
    hV.neg.exp
  have hZmeas : Measurable Z := hq.stronglyMeasurable.integral_prod_left'.measurable
  have hPriorD : HasGibbsDensity H := by
    apply (hasGibbsDensity_iff_integrable H).mpr
    by_contra hn
    have hz : P.map φ = 0 := hPrior.trans (tilted_of_not_integrable hn)
    have hh := congrArg (fun μ : Measure (X → ℝ) => μ univ) hz
    rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ] at hh
    exact one_ne_zero hh
  have hPost (y : Y → ℝ) : HasGibbsDensity (fun x => V x y) := by
    apply (hasGibbsDensity_iff_integrable _).mpr
    refine hPriorD.1.mono' (hq.comp measurable_prodMk_right).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    change ‖q x y‖ ≤ Real.exp (-H x)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    dsimp [q, V]
    have hn : 0 ≤ 1 / 2 * ∑ i, (t x i - y i) ^ 2 := by positivity
    linarith only [hn]
  have hZ (y : Y → ℝ) : 0 < Z y := (hPost y).2
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card Y
  let k := c / (∫ x, Real.exp (-H x))
  have hk : 0 < k := div_pos (by dsimp [c]; positivity) hPriorD.2
  let w (z : (X → ℝ) × (Y → ℝ)) := k * q z.1 z.2
  have hw : Measurable w := hq.const_mul k
  have hw₀ (z) : 0 ≤ w z := mul_nonneg hk.le (Real.exp_pos _).le
  have hJoint : P.map (fun ω => (φ ω, obs ω)) =
      ν.withDensity (fun z => ENNReal.ofReal (w z)) := by
    let e := observationShear t ht
    have he : Measurable e := e.measurable
    change P.map (e ∘ fun ω => (φ ω, ξ ω)) = _
    rw [← Measure.map_map he (hφ.prodMk hξ), hInd.map_prod_eq_prod_map_map hφ.aemeasurable hξ.aemeasurable,
      hPrior, hNoise, gibbsLaw, Measure.tilted, stdGaussianField_withDensity,
      prod_withDensity (by fun_prop) (by fun_prop), map_withDensity_equiv,
      observationShear_preserves t ht]
    congr 1
    funext z
    dsimp [Function.comp_def, e, observationShear, w, q, V]
    rw [← ENNReal.ofReal_mul (by positivity), neg_add, Real.exp_add]
    congr 1
    have hb : (∑ i, (z.2 i - t z.1 i) ^ 2) = ∑ i, (t z.1 i - z.2 i) ^ 2 := by
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hb]
    dsimp [k, c]
    ring_nf
  have hMarg : P.map obs = (volume : Measure (Y → ℝ)).withDensity
      (fun y => ENNReal.ofReal (k * Z y)) := by
    ext s hs
    have hpre : Prod.snd ⁻¹' s = (univ : Set (X → ℝ)) ×ˢ s := by ext; simp
    rw [show obs = Prod.snd ∘ (fun ω => (φ ω, obs ω)) from rfl, ← Measure.map_map
      measurable_snd (hφ.prodMk ho), hJoint, Measure.map_apply measurable_snd hs,
      withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs, hpre,
      setLIntegral_prod_symm _ hw.ennreal_ofReal.aemeasurable]
    apply lintegral_congr
    intro y
    rw [setLIntegral_univ]
    have hi : Integrable (fun x => k * q x y) := (hPost y).1.const_mul k
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => hw₀ (x, y)),
      integral_const_mul]
  let U (y : Y → ℝ) := -Real.log (Z y)
  have hU (y : Y → ℝ) : Real.exp (-U y) = Z y := by
    dsimp [U]
    rw [neg_neg, Real.exp_log (hZ y)]
  have hM : IsProbabilityMeasure (P.map obs) := ⟨by rw [Measure.map_apply ho MeasurableSet.univ]; simp⟩
  have hImage := gibbsLaw_of_probability_density U hZmeas.log.neg k hk (P.map obs)
    (by simpa only [hU] using hMarg)
  have hUeq : U = (fun y => -Real.log (∫ x, Real.exp (-H x - 1 / 2 * ∑ i,
      (t x i - y i) ^ 2))) := by
    funext y
    simp only [U, Z, q, V, neg_add, sub_eq_add_neg]
  refine ⟨hPriorD, hPost, hUeq ▸ hImage.1, ?_, hUeq ▸ hImage.2.symm⟩
  intro F hF hFI
  have hFW : Integrable (fun x => Real.exp (-H x) * F x) := by
    have hg : Integrable F (gibbsLaw H) := hPrior ▸
      (integrable_map_measure hF.aestronglyMeasurable hφ.aemeasurable).mpr hFI
    exact (integrable_tilted_iff hPriorD.1 F).mp hg
  have hSlice (y : Y → ℝ) : Integrable F (gibbsLaw fun x => V x y) := by
    apply (integrable_tilted_iff (hPost y).1 F).mpr
    refine hFW.norm.mono' ((hq.comp measurable_prodMk_right).mul hF).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le, V, neg_add, Real.exp_add]
    have hn : 0 ≤ 1 / 2 * ∑ i, (t x i - y i) ^ 2 := by positivity
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq (mul_one _)) (abs_nonneg _)
  refine ⟨hSlice, ?_⟩
  let N (y : Y → ℝ) := ∫ x, w (x, y) * F x
  let G (y : Y → ℝ) := ∫ x, F x ∂gibbsLaw (fun x => V x y)
  have hGN (y : Y → ℝ) : (k * Z y) * G y = N y := by
    dsimp only [G, N, gibbsLaw]
    rw [integral_tilted]
    change (k * Z y) * (∫ x, (q x y / Z y) * F x) = _
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [w]
    field_simp [(hZ y).ne']
  have hNmeas : Measurable N := (hw.mul (hF.comp measurable_fst)).stronglyMeasurable
    |>.integral_prod_left' |>.measurable
  have hGmeas : Measurable G := by
    have hGF : G = fun y => N y / (k * Z y) := by
      funext y
      apply (eq_div_iff (mul_pos hk (hZ y)).ne').mpr
      rw [mul_comm, hGN]
    rw [hGF]
    exact hNmeas.div (hZmeas.const_mul k)
  have hJFI : Integrable (fun z => w z * F z.1) ν := by
    apply (realDensity_integrable hw hw₀).mp
    rw [← hJoint]
    exact (integrable_map_measure (hF.comp measurable_fst).aestronglyMeasurable
      (hφ.prodMk ho).aemeasurable).mpr hFI
  have hGI : Integrable (fun ω => G (obs ω)) P := by
    apply (integrable_map_measure hGmeas.aestronglyMeasurable ho.aemeasurable).mp
    rw [hMarg, realDensity_integrable (hZmeas.const_mul k)
      (fun y => mul_nonneg hk.le (hZ y).le)]
    simpa only [hGN] using hJFI.integral_prod_right
  change _ =ᵐ[P] fun ω => G (obs ω)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ho.comap_le hFI
  · intro s _ _
    exact hGI.integrableOn
  · intro s hs _
    obtain ⟨b, hb, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    rw [← setIntegral_map hb hGmeas.aestronglyMeasurable ho.aemeasurable, hMarg,
      realDensity_setIntegral (hZmeas.const_mul k) (fun y => mul_nonneg hk.le (hZ y).le) G hb]
    simp_rw [hGN]
    have hjpre : obs ⁻¹' b = (fun ω => (φ ω, obs ω)) ⁻¹' (Prod.snd ⁻¹' b) := rfl
    rw [hjpre]
    change _ = ∫ ω in (fun ω => (φ ω, obs ω)) ⁻¹' (Prod.snd ⁻¹' b),
      (F ∘ Prod.fst) (φ ω, obs ω) ∂P
    rw [← setIntegral_map (measurable_snd hb)
      (hF.comp measurable_fst).aestronglyMeasurable (hφ.prodMk ho).aemeasurable, hJoint,
      realDensity_setIntegral hw hw₀ (F ∘ Prod.fst) (measurable_snd hb)]
    have hbprod : Prod.snd ⁻¹' b = (univ : Set (X → ℝ)) ×ˢ b := by ext; simp
    rw [hbprod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm]
    · rfl
    · simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, ν, Function.comp_apply]
        using (hJFI.integrableOn (s := (univ : Set (X → ℝ)) ×ˢ b))
  · exact (hGmeas.comp (comap_measurable obs)).stronglyMeasurable.aestronglyMeasurable

end Phi44.Proofs
