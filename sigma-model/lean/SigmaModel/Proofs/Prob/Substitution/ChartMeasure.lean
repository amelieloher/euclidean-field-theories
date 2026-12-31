module

public import SigmaModel.Proofs.Prob.Substitution.Coordinates
public import SigmaModel.Proofs.Prob.Substitution.ProductDensity

/-! Lebesgue density in orthonormal product hemisphere coordinates (L3866–3881,
P2:L1839–1845). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.ProbSubstitution

noncomputable section

variable {I : Type*} [Fintype I] {n : ℕ}

@[expose] def height (z : I → Amb (n-1)) : ℝ := ∏ i, Real.sqrt (1 - ‖z i‖ ^ 2)

@[expose] def areaFactor (n : ℕ) : ℝ≥0∞ := ((volume : Measure (Amb n)).toSphere univ)⁻¹

@[expose] def weight (z : I → Amb (n-1)) : ℝ≥0∞ :=
  areaFactor n ^ Fintype.card I * ENNReal.ofReal (height z)⁻¹

theorem measurable_weight : Measurable (weight : (I → Amb (n-1)) → ℝ≥0∞) := by
  unfold weight height
  exact measurable_const.mul (Measurable.ennreal_ofReal (by fun_prop))

theorem height_pos {z : I → Amb (n-1)} (hz : z ∈ disk) : 0 < height z := by
  unfold height
  apply Finset.prod_pos
  intro i _
  apply Real.sqrt_pos.mpr
  have hi := hz i
  nlinarith [norm_nonneg (z i)]

private theorem density_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {g : X → Y} (hg : Measurable g) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    (μ.map g).withDensity w = (μ.withDensity (w ∘ g)).map g := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hg hs, withDensity_apply _ (hs.preimage hg),
    ← lintegral_indicator hs, lintegral_map (hw.indicator hs) hg,
    ← lintegral_indicator (hs.preimage hg)]
  rfl

private def siteWeight (n : ℕ) (z : Amb (n-1)) : ℝ≥0∞ :=
  areaFactor n * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹

private theorem measurable_siteWeight : Measurable (siteWeight n) := by
  unfold siteWeight
  fun_prop

private theorem site_density (a : Sph n) (e : Amb (n-1) ≃ₗᵢ[ℝ] Bg.SpinTangent a) :
    (((volume : Measure (Amb (n-1))).restrict (Metric.ball 0 1)).withDensity
        (siteWeight n)).map e =
      ((volume : Measure (Bg.SpinTangent a)).restrict (Metric.ball 0 1)).withDensity
        (fun z => areaFactor n * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) := by
  have hvol := e.measurePreserving.restrict_preimage
    (measurableSet_ball (x := (0 : Bg.SpinTangent a)) (ε := 1))
  have he : e ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext z
    simp [Metric.mem_ball, dist_zero_right]
  rw [he] at hvol
  rw [← hvol.map_eq, density_map _ e.continuous.measurable (by fun_prop)]
  have he' : siteWeight n =
      (fun z : Bg.SpinTangent a =>
        areaFactor n * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) ∘ e := by
    funext z
    change areaFactor n * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ =
      areaFactor n * ENNReal.ofReal (Real.sqrt (1 - ‖e z‖ ^ 2))⁻¹
    rw [e.norm_map]
  rw [he']

private theorem product_density (hn : 0 < n) {a : Config I n} (e : Frame a) :
    Measure.pi (fun i =>
      ((volume : Measure (Bg.SpinTangent (a i))).restrict (Metric.ball 0 1)).withDensity
        (fun z => areaFactor n * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)) =
      ((volume.restrict disk).withDensity (weight : (I → Amb (n-1)) → ℝ≥0∞)).map
        (fun z i => e i (z i)) := by
  classical
  let μ := (volume : Measure (Amb (n-1))).restrict (Metric.ball 0 1)
  let ν := μ.withDensity (siteWeight n)
  let _ : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top' fun z =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (sphere_measure_ne_zero hn)) ENNReal.ofReal_ne_top
  let _ (i : I) : SigmaFinite (ν.map (e i)) :=
    (e i).toHomeomorph.measurableEmbedding.sigmaFinite_map
  have hp : Measure.pi (fun i => ν.map (e i)) =
      (Measure.pi (fun _ : I => ν)).map (fun z i => e i (z i)) :=
    (Measure.pi_map_pi (μ := fun _ : I => ν)
      (fun i => (e i).continuous.measurable.aemeasurable)).symm
  have hsite (i : I) : ν.map (e i) =
      ((volume : Measure (Bg.SpinTangent (a i))).restrict (Metric.ball 0 1)).withDensity
        (fun z => areaFactor n * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) :=
    site_density (a i) (e i)
  simp_rw [← hsite]
  rw [hp]
  have he : (Measure.pi fun _ : I => μ) = (volume : Measure (I → Amb (n-1))).restrict disk := by
    have hd : (disk : Set (I → Amb (n-1))) = univ.pi (fun _ : I => Metric.ball 0 1) := by
      ext z
      simp [disk, Metric.mem_ball, dist_zero_right]
    rw [volume_pi, hd, Measure.restrict_pi_pi]
  rw [show (Measure.pi fun _ : I => ν) =
      (Measure.pi fun _ : I => μ).withDensity (fun z => ∏ i, siteWeight n (z i)) from
    pi_density μ _ measurable_siteWeight, he]
  have hw : (fun z : I → Amb (n-1) => ∏ i, siteWeight n (z i)) = weight := by
    funext z
    simp only [siteWeight, weight, height, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← Finset.prod_inv_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [hw]

theorem chart_measure (hn : 0 < n) {a : Config I n} (e : Frame a) :
    ((productUnif I n).restrict (hemi a)).map Bg.ambientConfig =
      ((volume.restrict disk).withDensity (weight : (I → Amb (n-1)) → ℝ≥0∞)).map (graph e) := by
  have h := Bg.SphereGraphChart.proof n a
  dsimp only at h
  have he : hemi a = univ.pi (fun i => {q : Sph n | 0 < inner ℝ (a i : Amb n) (q : Amb n)}) := by
    ext q
    simp [hemi]
  change ((productUnif I n).restrict _).map Bg.ambientConfig = _ at h
  rw [← he] at h
  have hd := product_density hn e
  unfold areaFactor at hd
  rw [hd, Measure.map_map (by
    apply Measurable.of_eval
    intro i
    exact (Bg.SphereGraphArea.continuous_spinGraphChart (a i)).measurable.comp
      (measurable_pi_apply i)) (by
    apply Measurable.of_eval
    intro i
    exact (e i).continuous.measurable.comp (measurable_pi_apply i))] at h
  exact h

theorem chart_point_measure (hn : 0 < n) {a : Config I n} (e : Frame a) :
    (productUnif I n).restrict (hemi a) =
      ((volume.restrict disk).withDensity (weight : (I → Amb (n-1)) → ℝ≥0∞)).map (point e) := by
  let μ := (productUnif I n).restrict (hemi a)
  let ν := (volume.restrict disk).withDensity (weight : (I → Amb (n-1)) → ℝ≥0∞)
  have ha : Measurable (Bg.ambientConfig : Config I n → I → Amb n) :=
    Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hread : Measurable (read e) := (continuous_read e).measurable
  have hp := measurable_point e
  have he := congrArg (fun m => m.map (point e ∘ read e)) (chart_measure hn e)
  change (μ.map Bg.ambientConfig).map _ = (ν.map (graph e)).map _ at he
  rw [Measure.map_map (hp.comp hread) ha,
    Measure.map_map (hp.comp hread) (continuous_graph e).measurable] at he
  have hleft : μ.map (point e ∘ read e ∘ Bg.ambientConfig) = μ := by
    calc
      _ = μ.map id := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (measurableSet_hemi a)] with q hq
        exact point_read e hq
      _ = μ := Measure.map_id
  have hright : ν.map (point e ∘ read e ∘ graph e) = ν.map (point e) := by
    apply Measure.map_congr
    exact Filter.Eventually.of_forall fun z => by simp [Function.comp_apply, read_graph]
  exact hleft.symm.trans (he.trans hright)

theorem chart_lintegral (hn : 0 < n) {a : Config I n} (e : Frame a)
    {V : Set (Config I n)} (hV : MeasurableSet V)
    {f : Config I n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in hemi a ∩ V, f q ∂productUnif I n) =
      ∫⁻ z in disk ∩ point e ⁻¹' V, weight z * f (point e z) := by
  have hp := measurable_point e
  rw [inter_comm (hemi a) V, ← Measure.restrict_restrict hV, chart_point_measure hn e,
    Measure.restrict_map hp hV, restrict_withDensity (hV.preimage hp),
    Measure.restrict_restrict (hV.preimage hp), inter_comm (point e ⁻¹' V) disk,
    lintegral_map hf hp]
  exact lintegral_withDensity_eq_lintegral_mul _ measurable_weight (hf.comp hp)

end

end SigmaModel.ProbSubstitution
