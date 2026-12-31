module

public import SigmaModel.Proofs.Stiff.WallLimit.Geometry
public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Proofs.Bg.Gauss.Sphere.SphereChart
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Entropy.Exterior.ProductDensity

/-!
# ConditionalWallLimit: tangent coordinates and product sphere measure (P2:L2516–2517)

In the graph coordinates of the product of open hemispheres the Lebesgue integral with the
area factor is the product sphere integral, up to the total area of the sphere to the power of
the number of sites.
-/

public section

open MeasureTheory Set Metric SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.ConditionalWallLimit

noncomputable section

variable {X : Type} [Fintype X] {d : ℕ}

/-- Coordinates on the product, grouped by sites. -/
theorem measurePreserving_sites :
    MeasurePreserving (fun (z : EuclidCoords X d) (x : X) => euclidSite z x)
      volume (Measure.pi fun _ : X => (volume : Measure (Amb d))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.curry X (Fin d) ℝ)
      (Measure.pi fun _ : X × Fin d => (volume : Measure ℝ))
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
    let e := MeasurableEquiv.curry X (Fin d) ℝ
    refine (show MeasurePreserving e.symm _ _ from ?_).symm e.symm
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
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

theorem measurableEmbedding_sites :
    MeasurableEmbedding (fun (z : EuclidCoords X d) (x : X) => euclidSite z x) := by
  have hc : Continuous (fun (z : EuclidCoords X d) (x : X) => euclidSite z x) :=
    continuous_pi fun x => (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun a => continuous_apply (x, a))
  refine hc.measurableEmbedding fun a b h => funext fun p => ?_
  exact congrArg (fun v : Amb d => v p.2) (congrFun h p.1)

private theorem pi_ball_density (w : Amb d → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure (((volume : Measure (Amb d)).restrict (ball 0 1)).withDensity w)] :
    Measure.pi (fun _ : X => ((volume : Measure (Amb d)).restrict (ball 0 1)).withDensity w) =
      ((Measure.pi fun _ : X => (volume : Measure (Amb d))).restrict
        (univ.pi fun _ => ball 0 1)).withDensity (fun z => ∏ x, w (z x)) := by
  set μ := (volume : Measure (Amb d)).restrict (ball 0 1) with hμ
  set V : ℝ≥0∞ := μ univ with hV
  have hV0 : V ≠ 0 := by
    rw [hV, hμ, Measure.restrict_apply_univ]
    exact (measure_ball_pos _ _ one_pos).ne'
  have hVt : V ≠ ∞ := by
    rw [hV, hμ, Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_ne le_top (hV ▸ hVt)⟩
  have hn : IsProbabilityMeasure (normalize μ) :=
    isProbabilityMeasure_normalize (hV ▸ hV0) (hV ▸ hVt)
  have h1 : μ.withDensity w = (normalize μ).withDensity (V • w) := by
    rw [normalize, ← hV, withDensity_smul_measure, withDensity_smul V hw, smul_smul,
      ENNReal.inv_mul_cancel hV0 hVt, one_smul]
  have : IsFiniteMeasure ((normalize μ).withDensity (V • w)) := h1 ▸ inferInstance
  have h2 := EntropyExterior.pi_withDensity (I := X) (fun _ => normalize μ) (fun _ => V • w)
    fun _ => hw.const_smul V
  rw [h1, h2, EntropyExterior.normalize_pi (fun _ : X => μ) fun _ => hV ▸ hV0]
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
    ENNReal.inv_mul_cancel (pow_ne_zero _ hV0) (ENNReal.pow_ne_top hVt), one_smul,
    Measure.restrict_pi_pi]

/-- The graph density of one hemisphere has finite mass. -/
private theorem graph_density_finite (d : ℕ) : IsFiniteMeasure
    (((volume : Measure (Amb d)).restrict (Metric.ball 0 1)).withDensity fun a =>
      ((volume : Measure (Amb (d+1))).toSphere univ)⁻¹ *
        ENNReal.ofReal (Real.sqrt (1 - ‖a‖ ^ 2))⁻¹) := by
  have hsph : IsProbabilityMeasure (sphUnif (d+1)) := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  let T0 : Sph (d+1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hf0 : Module.finrank ℝ (Bg.SpinTangent T0) = d := by
    have h0 : (T0 : Amb (d+1)) ≠ 0 := by
      intro h
      have h1 : ‖(T0 : Amb (d+1))‖ = 1 := by simp [T0]
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (T0 : Amb (d+1)))
    rw [finrank_span_singleton h0, finrank_euclideanSpace_fin] at h
    change 1 + Module.finrank ℝ (Bg.SpinTangent T0) = d + 1 at h
    omega
  let J : Amb d ≃ₗᵢ[ℝ] Bg.SpinTangent T0 :=
    ((stdOrthonormalBasis ℝ (Bg.SpinTangent T0)).reindex (finCongr hf0)).repr.symm
  have h := Bg.SphereGraphChart.proof (ι := Unit) (d+1) (fun _ => T0)
  have hsf : SigmaFinite (((volume : Measure (Bg.SpinTangent T0)).restrict
      (Metric.ball 0 1)).withDensity fun z =>
        ((volume : Measure (Amb (d+1))).toSphere univ)⁻¹ *
          ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) :=
    SigmaFinite.withDensity_of_ne_top <| Filter.Eventually.of_forall fun _ =>
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (sphere_measure_ne_zero (Nat.succ_pos d)))
        ENNReal.ofReal_ne_top
  have h' := congrArg (fun μ : Measure (Unit → Amb (d+1)) => μ univ) h
  have hcm : Measurable fun (q : Unit → Sph (d+1)) (i : Unit) => (q i : Amb (d+1)) :=
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).measurable
  have hgm : Measurable fun (z : Unit → Bg.SpinTangent T0) (i : Unit) =>
      Bg.spinGraphChart T0 (z i) :=
    (continuous_pi fun i =>
      (Bg.SphereGraphArea.continuous_spinGraphChart T0).comp (continuous_apply i)).measurable
  rw [Measure.map_apply hcm MeasurableSet.univ, Measure.map_apply hgm MeasurableSet.univ,
    preimage_univ, preimage_univ, Measure.restrict_apply_univ, Measure.pi_univ] at h'
  simp only [Finset.univ_unique, Finset.prod_singleton] at h'
  have hmass : (((volume : Measure (Bg.SpinTangent T0)).restrict (Metric.ball 0 1)).withDensity
      (fun z => ((volume : Measure (Amb (d+1))).toSphere univ)⁻¹ *
        ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)) univ ≠ ∞ := by
    rw [← h']
    exact measure_ne_top _ _
  have hpre : J ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext a
    simp
  have hr := J.measurePreserving.restrict_preimage
    (measurableSet_ball (x := (0 : Bg.SpinTangent T0)) (ε := 1))
  rw [hpre] at hr
  refine ⟨lt_of_le_of_ne le_top ?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← hr.lintegral_comp_emb J.toHomeomorph.measurableEmbedding] at hmass
  simpa only [J.norm_map] using hmass

/-- The change of variables to tangent coordinates at a product base point. The test
vanishes outside the product of open hemispheres. -/
theorem integral_tangent_coords (T : X → Amb (d+1)) (e : X → Amb d →ₗᵢ[ℝ] Amb (d+1))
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
  let Ts : X → Sph (d+1) := fun x => ⟨T x, by simp [hT]⟩
  have hfin (x : X) : Module.finrank ℝ (Bg.SpinTangent (Ts x)) = d := by
    have hT0 : (Ts x : Amb (d+1)) ≠ 0 := by
      intro h
      have h1 : ‖(Ts x : Amb (d+1))‖ = 1 := hT x
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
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
  have hsph : IsProbabilityMeasure (sphUnif (d+1)) := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  -- the graph measures in coordinates
  have hν (x : X) : (((volume : Measure (Bg.SpinTangent (Ts x))).restrict (ball 0 1)).withDensity
      (fun z => σ⁻¹ * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)) =
      (((volume : Measure (Amb d)).restrict (ball 0 1)).withDensity w).map (I x) := by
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
  have hfinw : IsFiniteMeasure
      (((volume : Measure (Amb d)).restrict (Metric.ball 0 1)).withDensity w) :=
    graph_density_finite d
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
  set H : Set (Config X (d+1)) :=
    univ.pi (fun x => {q : Sph (d+1) | 0 < inner ℝ (Ts x : Amb (d+1)) (q : Amb (d+1))}) with hH
  have hsphere : ∫ q, Φ q ∂productUnif X (d+1) =
      ∫ v, normalizedExtension Φ (c v) ∂(Measure.pi fun x : X =>
        ((volume : Measure (Bg.SpinTangent (Ts x))).restrict (ball 0 1)).withDensity
          (fun z => σ⁻¹ * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)) := by
    have h0 : ∫ q, Φ q ∂productUnif X (d+1) = ∫ q in H, Φ q ∂productUnif X (d+1) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
      by_contra h
      exact hq fun x _ => hΦ q h x
    rw [h0, ← hce.integral_map, ← hchart, hcoe.integral_map]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
      (CompactLocalCentres.normalizedExtension_coe Φ q).symm)
  -- pass to coordinates
  have hmap : (Measure.pi fun x : X =>
        ((volume : Measure (Bg.SpinTangent (Ts x))).restrict (ball 0 1)).withDensity
          (fun z => σ⁻¹ * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)) =
      (Measure.pi fun _ : X => ((volume : Measure (Amb d)).restrict (ball 0 1)).withDensity w).map
        (fun s x => I x (s x)) := by
    have hfinm (x : X) : IsFiniteMeasure
        ((((volume : Measure (Amb d)).restrict (ball 0 1)).withDensity w).map (I x)) :=
      inferInstance
    rw [Measure.pi_map_pi fun x => (I x).continuous.measurable.aemeasurable]
    exact congrArg _ (funext hν)
  have hIe : MeasurableEmbedding (fun (s : X → Amb d) x => I x (s x)) := by
    refine Continuous.measurableEmbedding (continuous_pi fun x =>
      (I x).continuous.comp (continuous_apply x)) fun a b h => funext fun x => ?_
    exact (I x).injective (congrFun h x)
  rw [hsphere, hmap, hIe.integral_map, pi_ball_density w hw,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable fun s : X → Amb d => ∏ x, w (s x) from
        Finset.measurable_prod _ fun x _ => hw.comp (measurable_pi_apply x))]
  swap
  · refine Filter.Eventually.of_forall fun s => ?_
    exact ENNReal.prod_lt_top fun x _ =>
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hσ0)) ENNReal.ofReal_lt_top
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_ball),
    ← integral_const_mul, ← measurePreserving_sites.integral_comp measurableEmbedding_sites]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  by_cases hz : (fun x => euclidSite z x) ∈ univ.pi fun _ : X => ball (0 : Amb d) 1
  · rw [indicator_of_mem hz, indicator_of_mem hz]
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
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

end

end SigmaModel.ConditionalWallLimit
