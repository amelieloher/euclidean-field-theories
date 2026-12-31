module

public import SigmaModel.Defs.Stiff.Potential
public import SigmaModel.Proofs.Bg.Gauss.Sphere.SphereChart
public import SigmaModel.Proofs.Entropy.Exterior.ProductDensity
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# GradNormalizedWallLimit: tangent coordinates and product sphere measure (P2:L2516–2517)

In the graph coordinates of a product of open hemispheres the Lebesgue integral with the area
factor is the product sphere integral, up to the total area of the sphere to the number of sites.
-/

public section

open MeasureTheory Set Metric SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

variable {X : Type} [Fintype X] {d : ℕ}

/-- Coordinates on the product, grouped by sites. -/
private theorem sitesPreserving [DecidableEq X] :
    MeasurePreserving (fun (z : EuclidCoords X d) (x : X) => euclidSite z x)
      volume (Measure.pi fun _ : X => (volume : Measure (Amb d))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.curry X (Fin d) ℝ)
      (Measure.pi fun _ : X × Fin d => (volume : Measure ℝ))
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
    let e := MeasurableEquiv.curry X (Fin d) ℝ
    refine (show MeasurePreserving e.symm _ _ from ?_).symm e.symm
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [MeasurableEquiv.map_apply]
    have hp : e.symm ⁻¹' univ.pi s = univ.pi fun i => univ.pi fun j => s (i, j) := by
      ext x
      simp [e, MeasurableEquiv.curry, Function.uncurry]
    rw [hp, Measure.pi_pi, Fintype.prod_prod_type]
    simp only [Measure.pi_pi]
  have h2 : MeasurePreserving
      (fun (f : X → Fin d → ℝ) (x : X) => (WithLp.toLp 2 (f x) : Amb d))
      (Measure.pi fun _ : X => (volume : Measure (Fin d → ℝ)))
      (Measure.pi fun _ : X => (volume : Measure (Amb d))) :=
    measurePreserving_pi _ _ fun _ => PiLp.volume_preserving_toLp (Fin d)
  exact h2.comp h1

private theorem sitesEmbedding :
    MeasurableEmbedding (fun (z : EuclidCoords X d) (x : X) => euclidSite z x) := by
  have hc : Continuous (fun (z : EuclidCoords X d) (x : X) => euclidSite z x) :=
    continuous_pi fun x => (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun a => continuous_apply (x, a))
  refine hc.measurableEmbedding fun a b h => funext fun p => ?_
  exact congrArg (fun v : Amb d => v p.2) (congrFun h p.1)

private theorem pi_density [DecidableEq X] (μ : Measure (Amb d)) [IsFiniteMeasure μ]
    (h0 : μ univ ≠ 0) (w : Amb d → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure (μ.withDensity w)] :
    Measure.pi (fun _ : X => μ.withDensity w) =
      (Measure.pi fun _ : X => μ).withDensity (fun z => ∏ x, w (z x)) := by
  set V : ℝ≥0∞ := μ univ with hV
  have hVt : V ≠ ∞ := measure_ne_top _ _
  have hn : IsProbabilityMeasure (normalize μ) := isProbabilityMeasure_normalize h0 hVt
  have h1 : μ.withDensity w = (normalize μ).withDensity (V • w) := by
    rw [normalize, ← hV, withDensity_smul_measure, withDensity_smul V hw, smul_smul,
      ENNReal.inv_mul_cancel h0 hVt, one_smul]
  have : IsFiniteMeasure ((normalize μ).withDensity (V • w)) := h1 ▸ inferInstance
  have h2 := EntropyExterior.pi_withDensity (I := X) (fun _ => normalize μ) (fun _ => V • w)
    fun _ => hw.const_smul V
  rw [h1, h2, EntropyExterior.normalize_pi (fun _ : X => μ) fun _ => h0]
  have h3 : (fun z : X → Amb d => ∏ x, (V • w) (z x)) =
      V ^ Fintype.card X • fun z => ∏ x, w (z x) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  have hm : Measurable fun z : X → Amb d => ∏ x, w (z x) :=
    Finset.measurable_prod _ fun x _ => hw.comp (measurable_pi_apply x)
  have h4 : (Measure.pi fun _ : X => μ) univ = V ^ Fintype.card X := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, hV]
  rw [h3, normalize, h4, withDensity_smul_measure, withDensity_smul _ hm, smul_smul,
    ENNReal.inv_mul_cancel (pow_ne_zero _ h0) (ENNReal.pow_ne_top hVt), one_smul]

/-- The change of variables to tangent coordinates at a product base point. The test vanishes
outside the product of open hemispheres. -/
theorem integral_cap_coords [DecidableEq X] [Nonempty X] (T : X → Amb (d+1))
    (e : X → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (hT : ∀ x, ‖T x‖ = 1) (he : ∀ x a, inner ℝ (T x) (e x a) = 0)
    (Φ : Config X (d+1) → ℝ)
    (hΦ : ∀ q, Φ q ≠ 0 → ∀ x, 0 < inner ℝ (T x) (q x : Amb (d+1))) :
    ∫ z : EuclidCoords X d, (univ.pi fun _ : X => ball (0 : Amb d) 1).indicator
        (fun s => normalizedExtension Φ (fun x => spinAt (T x) (e x) (s x)) *
          ∏ x, (Real.sqrt (1 - ‖s x‖^2))⁻¹) (fun x => euclidSite z x) =
      (((volume : Measure (Amb (d+1))).toSphere univ).toReal) ^ Fintype.card X *
        ∫ q, Φ q ∂productUnif X (d+1) := by
  set σ := ((volume : Measure (Amb (d+1))).toSphere univ) with hσ
  have hσ0 : σ ≠ 0 := sphere_measure_ne_zero (Nat.succ_pos d)
  have hσt : σ ≠ ∞ := measure_ne_top _ _
  have hσr : σ.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hσ0, hσt⟩
  have : IsProbabilityMeasure (sphUnif (d+1)) := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  let Ts : X → Sph (d+1) := fun x => ⟨T x, by simp [hT]⟩
  have hfin (x : X) : Module.finrank ℝ (Bg.SpinTangent (Ts x)) = d := by
    have hT0 : (Ts x : Amb (d+1)) ≠ 0 := by
      rw [← norm_ne_zero_iff]
      change ‖T x‖ ≠ 0
      rw [hT]
      exact one_ne_zero
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (Ts x : Amb (d+1)))
    rw [finrank_span_singleton hT0, finrank_euclideanSpace_fin] at h
    change 1 + Module.finrank ℝ (Bg.SpinTangent (Ts x)) = d + 1 at h
    omega
  have hmem (x : X) (a : Amb d) : e x a ∈ Bg.SpinTangent (Ts x) :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (he x a)
  let E (x : X) : Amb d →ₗᵢ[ℝ] Bg.SpinTangent (Ts x) :=
    { toLinearMap := (e x).toLinearMap.codRestrict _ (hmem x)
      norm_map' := fun a => (e x).norm_map a }
  let I (x : X) : Amb d ≃ₗᵢ[ℝ] Bg.SpinTangent (Ts x) :=
    (E x).toLinearIsometryEquiv (by rw [finrank_euclideanSpace_fin, hfin])
  have hI (x : X) (a : Amb d) : (I x a : Amb (d+1)) = e x a := rfl
  set c : (∀ x : X, Bg.SpinTangent (Ts x)) → X → Amb (d+1) :=
    fun w x => Bg.spinGraphChart (Ts x) (w x) with hc
  have hchart := Bg.SphereGraphChart.proof (ι := X) (d+1) Ts
  simp only at hchart
  let w : Amb d → ℝ≥0∞ := fun a => σ⁻¹ * ENNReal.ofReal (Real.sqrt (1 - ‖a‖ ^ 2))⁻¹
  have hw : Measurable w := by
    refine Measurable.const_mul (ENNReal.measurable_ofReal.comp ?_) _
    exact (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_norm.pow 2))).measurable.inv
  have hwt (a : Amb d) : w a ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hσ0) ENNReal.ofReal_ne_top
  set μ : Measure (Amb d) := (volume : Measure (Amb d)).restrict (ball 0 1) with hμ
  have hμf : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  have hsf : SigmaFinite (μ.withDensity w) := SigmaFinite.withDensity_of_ne_top' hwt
  -- the graph measures in coordinates
  have hν (x : X) : (((volume : Measure (Bg.SpinTangent (Ts x))).restrict (ball 0 1)).withDensity
      (fun z => σ⁻¹ * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)) =
      (μ.withDensity w).map (I x) := by
    have hp := (I x).measurePreserving
    have hpre : (I x) ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
      ext a
      simp
    have hr := hp.restrict_preimage (measurableSet_ball (x := (0 : Bg.SpinTangent (Ts x)))
      (ε := 1))
    rw [hpre] at hr
    have hemb := (I x).toHomeomorph.measurableEmbedding
    ext A hA
    rw [Measure.map_apply hp.measurable hA, withDensity_apply _ hA,
      withDensity_apply _ (hp.measurable hA),
      ← hr.setLIntegral_comp_preimage_emb hemb]
    refine lintegral_congr fun a => ?_
    simp only [w, (I x).norm_map]
  -- the sphere side
  have hcoe : MeasurableEmbedding (fun (q : Config X (d+1)) x => (q x : Amb (d+1))) := by
    refine Continuous.measurableEmbedding
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)) fun a b h => ?_
    exact funext fun x => Subtype.ext (congrFun h x)
  have hce : MeasurableEmbedding c := by
    refine Continuous.measurableEmbedding (continuous_pi fun x =>
      (Bg.SphereGraphArea.continuous_spinGraphChart (Ts x)).comp (continuous_apply x))
      fun a b h => funext fun x => Subtype.ext ?_
    have key (v : Bg.SpinTangent (Ts x)) :
        (v : Amb (d+1)) = Bg.spinGraphChart (Ts x) v -
          inner ℝ (Ts x : Amb (d+1)) (Bg.spinGraphChart (Ts x) v) • (Ts x : Amb (d+1)) := by
      have hv : inner ℝ (Ts x : Amb (d+1)) (v : Amb (d+1)) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.property
      have h1 : ‖(Ts x : Amb (d+1))‖ = 1 := hT x
      rw [Bg.spinGraphChart, inner_add_right, real_inner_smul_right, hv, add_zero,
        real_inner_self_eq_norm_sq, h1, one_pow, mul_one, add_sub_cancel_left]
    have hx : Bg.spinGraphChart (Ts x) (a x) = Bg.spinGraphChart (Ts x) (b x) := congrFun h x
    rw [key (a x), key (b x), hx]
  have hsphere : ∫ q, Φ q ∂productUnif X (d+1) =
      ∫ v, normalizedExtension Φ (c v) ∂(Measure.pi fun x : X =>
        ((volume : Measure (Bg.SpinTangent (Ts x))).restrict (ball 0 1)).withDensity
          (fun z => σ⁻¹ * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)) := by
    set H : Set (Config X (d+1)) :=
      univ.pi (fun x => {q : Sph (d+1) | 0 < inner ℝ (Ts x : Amb (d+1)) (q : Amb (d+1))}) with hH
    have h0 : ∫ q, Φ q ∂productUnif X (d+1) = ∫ q in H, Φ q ∂productUnif X (d+1) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
      by_contra h
      exact hq fun x _ => hΦ q h x
    rw [h0, ← hce.integral_map, ← hchart, hcoe.integral_map]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
      (CompactLocalCentres.normalizedExtension_coe Φ q).symm)
  have hmap : (Measure.pi fun x : X =>
        ((volume : Measure (Bg.SpinTangent (Ts x))).restrict (ball 0 1)).withDensity
          (fun z => σ⁻¹ * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)) =
      (Measure.pi fun _ : X => μ.withDensity w).map (fun s x => I x (s x)) := by
    have (x : X) : SigmaFinite ((μ.withDensity w).map (I x)) := by
      have h := (I x).toHomeomorph.toMeasurableEquiv.sigmaFinite_map (μ := μ.withDensity w)
      exact h
    rw [Measure.pi_map_pi fun x => (I x).continuous.measurable.aemeasurable]
    exact congrArg _ (funext hν)
  -- the one-site mass is finite, since the product is the image of a subprobability
  have hfinw : IsFiniteMeasure (μ.withDensity w) := by
    have hmass : (Measure.pi fun _ : X => μ.withDensity w) univ ≤ 1 := by
      have h := congrArg (fun ν : Measure (X → Amb (d+1)) => ν univ) hchart
      have hcm : Measurable c := hce.measurable
      have hsm : Measurable fun (s : X → Amb d) (x : X) => I x (s x) :=
        (continuous_pi fun x => (I x).continuous.comp (continuous_apply x)).measurable
      change _ = (Measure.map c _) univ at h
      rw [Measure.map_apply hcoe.measurable MeasurableSet.univ,
        Measure.map_apply hcm MeasurableSet.univ, preimage_univ, preimage_univ, hmap,
        Measure.map_apply hsm MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ] at h
      rw [← h]
      have : IsProbabilityMeasure (Measure.pi fun _ : X => sphUnif (d+1)) := inferInstance
      exact prob_le_one
    refine ⟨lt_of_le_of_ne le_top fun htop => ?_⟩
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, htop,
      ENNReal.top_pow Fintype.card_ne_zero] at hmass
    exact absurd hmass (by simp)
  have hIe : MeasurableEmbedding (fun (s : X → Amb d) x => I x (s x)) := by
    refine Continuous.measurableEmbedding (continuous_pi fun x =>
      (I x).continuous.comp (continuous_apply x)) fun a b h => funext fun x => ?_
    exact (I x).injective (congrFun h x)
  have hμ0 : μ univ ≠ 0 := by
    rw [hμ, Measure.restrict_apply_univ]
    exact (measure_ball_pos _ _ one_pos).ne'
  have hpi : Measure.pi (fun _ : X => μ.withDensity w) =
      ((Measure.pi fun _ : X => (volume : Measure (Amb d))).restrict
        (univ.pi fun _ => ball 0 1)).withDensity (fun z => ∏ x, w (z x)) := by
    rw [Measure.restrict_pi_pi]
    exact pi_density μ hμ0 w hw
  have hm : Measurable fun s : X → Amb d => ∏ x, w (s x) :=
    Finset.measurable_prod _ fun x _ => hw.comp (measurable_pi_apply x)
  rw [hsphere, hmap, hIe.integral_map, hpi, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun s => ENNReal.prod_lt_top fun x _ => (hwt _).lt_top),
    ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_ball),
    ← integral_const_mul, ← sitesPreserving.integral_comp sitesEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : (fun x => euclidSite z x) ∈ univ.pi fun _ : X => ball (0 : Amb d) 1
  · simp only [indicator_of_mem hz]
    have hprod : (∏ x, w (euclidSite z x)).toReal =
        (σ.toReal ^ Fintype.card X)⁻¹ * ∏ x, (Real.sqrt (1 - ‖euclidSite z x‖^2))⁻¹ := by
      rw [ENNReal.toReal_prod, ← inv_pow, ← Finset.card_univ, ← Finset.prod_const,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have hcI : (c fun x => I x (euclidSite z x)) =
        fun x => spinAt (T x) (e x) (euclidSite z x) := by
      funext x
      change Real.sqrt (1 - ‖I x (euclidSite z x)‖^2) • T x + (I x (euclidSite z x) : Amb (d+1)) =
        _
      rw [(I x).norm_map, hI]
      rfl
    rw [hprod, hcI, smul_eq_mul]
    field_simp
  · simp only [indicator_of_notMem hz, mul_zero]

end

end SigmaModel.GradNormalizedWallLimit
