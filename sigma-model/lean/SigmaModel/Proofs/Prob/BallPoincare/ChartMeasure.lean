module

public import SigmaModel.Proofs.Prob.BallPoincare.Chart
public import SigmaModel.Proofs.Prob.BallPoincare.ProductMeasure

/-! Uniform comparison of graph and chord-ball measures, P2:L3933–3937. -/

public section

open MeasureTheory Set Metric SigmaModel.Bg
open scoped ENNReal

namespace SigmaModel.BallPoincare

noncomputable section

variable {I : Type*} [Fintype I]

private def areaFactor : ℝ≥0∞ := ((volume : Measure (Amb 3)).toSphere univ)⁻¹

private theorem areaFactor_ne_zero : areaFactor ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

private theorem areaFactor_ne_top : areaFactor ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (sphere_measure_ne_zero (by decide))

private def graphDensity (e : Sph 3) (z : SpinTangent e) : ℝ≥0∞ :=
  areaFactor * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹

private def graphLaw (e : Sph 3) : Measure (SpinTangent e) :=
  ((volume : Measure (SpinTangent e)).restrict (ball 0 1)).withDensity (graphDensity e)

private theorem graphLaw_finite (e : Sph 3) : IsFiniteMeasure (graphLaw e) := by
  let : IsFiniteMeasure (sphUnif 3) := isFiniteMeasure_normalize _
  have he := SphereGraphArea.map_restrict_graph e
  have hm := congrArg (fun μ : Measure (Amb 3) => μ univ) he
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Measure.map_apply (SphereGraphArea.continuous_spinGraphChart e).measurable
      MeasurableSet.univ, preimage_univ, preimage_univ] at hm
  exact ⟨by
    rw [← show _ = graphLaw e univ from hm]
    exact measure_lt_top _ _⟩

private def ambientBall (q : Config I 3) (r : ℝ) : Set (I → Amb 3) :=
  {v | ∀ i, ‖v i - (q i : Amb 3)‖ < r}

private theorem measurableSet_ambientBall (q : Config I 3) (r : ℝ) :
    MeasurableSet (ambientBall q r) := by
  rw [show ambientBall q r = ⋂ i, {v : I → Amb 3 | ‖v i - (q i : Amb 3)‖ < r}
    by ext v; simp [ambientBall]]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    (((continuous_apply i).sub continuous_const).norm.measurable) measurable_const

omit [Fintype I] in
private theorem measurable_ambientConfig : Measurable (ambientConfig (ι := I) (n := 3)) :=
  Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i)

omit [Fintype I] in
private theorem cap_subset_hemisphere (q : Config I 3) {r : ℝ} (hr : r < 1) :
    ambientConfig ⁻¹' ambientBall q r ⊆
      univ.pi (fun i => {v : Sph 3 | 0 < inner ℝ (q i : Amb 3) (v : Amb 3)}) := by
  intro v hv
  rw [mem_univ_pi]
  intro i
  have hi : ‖(v i : Amb 3) - (q i : Amb 3)‖ < r := hv i
  have hn := norm_sub_sq_real (v i : Amb 3) (q i : Amb 3)
  rw [real_inner_comm] at hn
  simp only [norm_eq_of_mem_sphere, one_pow] at hn
  change 0 < inner ℝ (q i : Amb 3) (v i : Amb 3)
  nlinarith [norm_nonneg ((v i : Amb 3) - (q i : Amb 3))]

/-- Ambient image of the unnormalized chord ball in the product graph chart. -/
private theorem map_cap_eq (q : Config I 3) {r : ℝ} (hr : r < 1) :
    ((productUnif I 3).restrict {v | ∀ i, dist (v i) (q i) < r}).map ambientConfig =
      ((Measure.pi fun i => graphLaw (q i)).restrict (graph q ⁻¹' ambientBall q r)).map
        (graph q) := by
  let H : Set (Config I 3) :=
    univ.pi fun i => {v : Sph 3 | 0 < inner ℝ (q i : Amb 3) (v : Amb 3)}
  let B := ambientBall q r
  have hB := measurableSet_ambientBall q r
  have hm := measurable_ambientConfig (I := I)
  have he : {v : Config I 3 | ∀ i, dist (v i) (q i) < r} =
      ambientConfig ⁻¹' B := by
    ext v
    simp [B, ambientBall, ambientConfig, dist_eq_norm, Subtype.dist_eq]
  have hsub := cap_subset_hemisphere q hr
  have h := Bg.SphereGraphChart.proof 3 q
  change ((productUnif I 3).restrict H).map ambientConfig =
    (Measure.pi fun i => graphLaw (q i)).map (graph q) at h
  rw [he, ← inter_eq_left.mpr hsub, ← Measure.restrict_restrict
    (hB.preimage hm), ← Measure.restrict_map hm hB, h,
    Measure.restrict_map (continuous_graph q).measurable hB]

private theorem density_bounds (e : Sph 3) (z : SpinTangent e) (hz : ‖z‖ < 1 / 2) :
    areaFactor ≤ graphDensity e z ∧ graphDensity e z ≤ 2 * areaFactor := by
  have hz0 := norm_nonneg z
  have hs : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
  have hh := Real.sq_sqrt hs
  have hp := Real.sqrt_nonneg (1 - ‖z‖ ^ 2)
  have hl : 1 / 2 ≤ Real.sqrt (1 - ‖z‖ ^ 2) := by nlinarith
  have hu : Real.sqrt (1 - ‖z‖ ^ 2) ≤ 1 := by nlinarith
  have hlow : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div, le_div_iff₀ (by linarith)]
    simp
  have hhigh : ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ≤ 2 := by
    conv_rhs => rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  constructor
  · simpa only [graphDensity, mul_one] using mul_le_mul_right hlow areaFactor
  · rw [graphDensity, mul_comm 2]
    exact mul_le_mul_right hhigh areaFactor

private theorem graphLaw_restrict_bounds (e : Sph 3) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 2) :
    let V := (volume : Measure (SpinTangent e)).restrict (ball 0 r)
    areaFactor • V ≤ (graphLaw e).restrict (ball 0 r) ∧
      (graphLaw e).restrict (ball 0 r) ≤ (2 * areaFactor) • V := by
  dsimp only
  have h : ball (0 : SpinTangent e) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
  rw [graphLaw, restrict_withDensity measurableSet_ball,
    Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr h]
  constructor
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem measurableSet_ball (μ := volume)] with z hz
    exact (density_bounds e z ((mem_ball_zero_iff.mp hz).trans hr')).1
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem measurableSet_ball (μ := volume)] with z hz
    exact (density_bounds e z ((mem_ball_zero_iff.mp hz).trans hr')).2

private theorem restrict_product_bounds (q : Config I 3) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 2) :
    let V := (volume : Measure (∀ i, SpinTangent (q i))).restrict (ball 0 r)
    let W := (Measure.pi fun i => graphLaw (q i)).restrict (ball 0 r)
    areaFactor ^ Fintype.card I • V ≤ W ∧
      W ≤ (2 * areaFactor) ^ Fintype.card I • V := by
  let (i : I) := graphLaw_finite (q i)
  let (i : I) : IsFiniteMeasure
      ((volume : Measure (SpinTangent (q i))).restrict (ball 0 r)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
  dsimp only
  rw [ball_pi _ hr, Measure.restrict_pi_pi, volume_pi, Measure.restrict_pi_pi]
  constructor
  · rw [← pi_measure_smul _ _ areaFactor_ne_top]
    exact pi_measure_mono fun i => (graphLaw_restrict_bounds (q i) hr hr').1
  · rw [← pi_measure_smul _ _ (ENNReal.mul_ne_top (by norm_num) areaFactor_ne_top)]
    exact pi_measure_mono fun i => (graphLaw_restrict_bounds (q i) hr hr').2

private theorem graph_preimage_ball_upper (q : Config I 3) {r : ℝ} (hr : 0 < r) :
    graph q ⁻¹' ambientBall q r ⊆ ball 0 r := by
  rw [ball_pi _ hr]
  intro z hz
  rw [mem_univ_pi]
  intro i
  change z i ∈ ball 0 r
  rw [mem_ball_zero_iff]
  exact (graph_chord_lower (q i) (z i)).trans_lt (hz i)

private theorem graph_preimage_ball_lower (q : Config I 3) {r s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hrs : 2 * s ≤ r) :
    ball (0 : ∀ i, SpinTangent (q i)) s ⊆ graph q ⁻¹' ambientBall q r := by
  rw [ball_pi _ hs]
  intro z hz
  rw [mem_univ_pi] at hz
  intro i
  have hi := mem_ball_zero_iff.mp (hz i)
  exact ((graph_chord_bounds (q i) (z i) (hi.le.trans hs')).2.trans_lt
    (by linarith)).trans_le hrs

private def cap (q : Config I 3) (r : ℝ) : Measure (I → Amb 3) :=
  ((productUnif I 3).restrict {v | ∀ i, dist (v i) (q i) < r}).map ambientConfig

private def chartBall (q : Config I 3) (r : ℝ) : Measure (I → Amb 3) :=
  ((volume : Measure (∀ i, SpinTangent (q i))).restrict (ball 0 r)).map (graph q)

private theorem cap_upper (q : Config I 3) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    cap q r ≤ (2 * areaFactor) ^ Fintype.card I • chartBall q r := by
  rw [cap, map_cap_eq q (by linarith), chartBall, ← Measure.map_smul _
    (continuous_graph q).measurable.aemeasurable]
  apply Measure.map_mono _ (continuous_graph q).measurable
  exact (Measure.restrict_mono_set _ (graph_preimage_ball_upper q hr)).trans
    (restrict_product_bounds q hr hr').2

private theorem cap_lower (q : Config I 3) {r s : ℝ} (hs : 0 < s)
    (hs' : s < 1 / 2) (hr' : r < 1) (hrs : 2 * s ≤ r) :
    areaFactor ^ Fintype.card I • chartBall q s ≤ cap q r := by
  rw [cap, map_cap_eq q hr', chartBall, ← Measure.map_smul _
    (continuous_graph q).measurable.aemeasurable]
  apply Measure.map_mono _ (continuous_graph q).measurable
  exact (restrict_product_bounds q hs hs').1.trans
    (Measure.restrict_mono_set _ (graph_preimage_ball_lower q hs (by linarith) hrs))

private theorem cap_mass (q : Config I 3) (r : ℝ) :
    cap q r univ = (productUnif I 3).restrict {v | ∀ i, dist (v i) (q i) < r} univ := by
  rw [cap, Measure.map_apply measurable_ambientConfig MeasurableSet.univ, preimage_univ]

private theorem chartBall_mass (q : Config I 3) (r : ℝ) :
    chartBall q r univ = volume (ball (0 : ∀ i, SpinTangent (q i)) r) := by
  rw [chartBall, Measure.map_apply (continuous_graph q).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

private theorem chartBall_mass_pos (q : Config I 3) {r : ℝ} (hr : 0 < r) :
    chartBall q r univ ≠ 0 := by
  rw [chartBall_mass]
  exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩).ne'

private theorem chartBall_mass_finite (q : Config I 3) (r : ℝ) :
    chartBall q r univ ≠ ∞ := by
  rw [chartBall_mass]
  exact measure_ball_lt_top.ne

private theorem chartBall_mass_scale (q : Config I 3) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    chartBall q (s * r) univ =
      ENNReal.ofReal (s ^ Module.finrank ℝ (∀ i, SpinTangent (q i))) * chartBall q r univ := by
  simp only [chartBall_mass]
  exact Measure.addHaar_ball_mul_of_pos volume 0 hs r

private theorem tangent_finrank (e : Sph 3) : Module.finrank ℝ (SpinTangent e) = 2 := by
  have he : (e : Amb 3) ≠ 0 := by
    intro h
    have hn : ‖(e : Amb 3)‖ = 1 := by simp
    simp [h] at hn
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e : Amb 3))
  rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at h
  change 1 + Module.finrank ℝ (SpinTangent e) = 3 at h
  omega

theorem finrank_tangent_product (q : Config I 3) :
    Module.finrank ℝ (∀ i, SpinTangent (q i)) = 2 * Fintype.card I := by
  rw [Module.finrank_pi_fintype]
  simp [tangent_finrank, mul_comm]

private theorem normalize_cap (q : Config I 3) (r : ℝ) :
    normalize (cap q r) = (probProductBall q r).map ambientConfig := by
  rw [normalize, cap_mass, cap, probProductBall, normalize,
    Measure.map_smul _ measurable_ambientConfig.aemeasurable]

private theorem normalize_chartBall (q : Config I 3) (r : ℝ) :
    normalize (chartBall q r) =
      (normalize ((volume : Measure (∀ i, SpinTangent (q i))).restrict (ball 0 r))).map
        (graph q) := by
  rw [normalize, chartBall_mass, chartBall, normalize, Measure.restrict_apply_univ,
    Measure.map_smul _ (continuous_graph q).measurable.aemeasurable]

private theorem normalize_le_of_mass_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {a K : ℝ≥0∞} (h : μ ≤ a • ν)
    (hμ : μ univ ≠ 0) (hμ' : μ univ ≠ ∞)
    (hν : ν univ ≠ 0) (hν' : ν univ ≠ ∞)
    (hm : a * ν univ ≤ K * μ univ) :
    normalize μ ≤ K • normalize ν := by
  have hc : (μ univ)⁻¹ * a ≤ K * (ν univ)⁻¹ := by
    apply (ENNReal.mul_le_mul_iff_left hν hν').mp
    calc
      ((μ univ)⁻¹ * a) * ν univ ≤ (μ univ)⁻¹ * (K * μ univ) := by
        rw [mul_assoc]
        exact mul_le_mul_right hm _
      _ = (K * (ν univ)⁻¹) * ν univ := by
        calc
          _ = K * ((μ univ)⁻¹ * μ univ) := by ac_rfl
          _ = K * ((ν univ)⁻¹ * ν univ) := by
            rw [ENNReal.inv_mul_cancel hμ hμ', ENNReal.inv_mul_cancel hν hν']
          _ = _ := by ac_rfl
  unfold normalize
  calc
    _ ≤ (μ univ)⁻¹ • (a • ν) := smul_le_smul_left _ h
    _ ≤ _ := by
      rw [smul_smul, smul_smul]
      exact Measure.le_iff'.mpr fun s => by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact mul_le_mul_left hc _

/-- Normalized small chord balls are dominated by normalized tangent balls;
the normalized tangent balls in turn are dominated by the enclosing chord balls. -/
theorem normalized_chart_comparison (q : Config I 3) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 10) :
    let V := normalize ((volume : Measure (∀ i, SpinTangent (q i))).restrict (ball 0 r))
    (probProductBall q r).map ambientConfig ≤
      (2 : ℝ≥0∞) ^ (3 * Fintype.card I) • V.map (graph q) ∧
    V.map (graph q) ≤
      ((2 : ℝ≥0∞) ^ Fintype.card I * 3 ^ (2 * Fintype.card I)) •
        (probProductBall q (3 * r)).map ambientConfig := by
  let a := areaFactor ^ Fintype.card I
  let b := (2 * areaFactor) ^ Fintype.card I
  let m := Fintype.card I
  let d := 2 * m
  have ha : a ≠ 0 := pow_ne_zero _ areaFactor_ne_zero
  have hat : a ≠ ∞ := ENNReal.pow_ne_top areaFactor_ne_top
  have hb : b = 2 ^ m * a := mul_pow _ _ _
  have hsmall := cap_lower q (s := r / 2) (r := r) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hlarge := cap_lower q (s := r) (r := 3 * r) hr (by linarith)
    (by linarith) (by linarith)
  have hsupp := cap_upper q hr (by linarith)
  have hlupp := cap_upper q (r := 3 * r) (by linarith) (by linarith)
  have hsm : chartBall q r univ = (2 : ℝ≥0∞) ^ d * chartBall q (r / 2) univ := by
    have h := chartBall_mass_scale q (s := 2) (by norm_num) (r / 2)
    rw [show 2 * (r / 2) = r by ring, finrank_tangent_product] at h
    simpa [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), d, m] using h
  have hlm : chartBall q (3 * r) univ = (3 : ℝ≥0∞) ^ d * chartBall q r univ := by
    have h := chartBall_mass_scale q (s := 3) (by norm_num) r
    rw [finrank_tangent_product] at h
    simpa [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), d, m] using h
  have hcap0 (s : ℝ) (hs : 0 < s) : cap q s univ ≠ 0 := by
    rw [cap_mass]
    have hp := productBall_probability q hs
    intro hz
    have he := hp.measure_univ
    simp [probProductBall, normalize, hz] at he
  have hcapt (s : ℝ) : cap q s univ ≠ ∞ := by
    rw [cap_mass]
    let := isProbabilityMeasure_sphUnif (n := 3) (by decide)
    let : IsProbabilityMeasure (productUnif I 3) := by unfold productUnif; infer_instance
    exact measure_ne_top _ _
  have hboundS : b * chartBall q r univ ≤ 2 ^ (3 * m) * cap q r univ := by
    have h := hsmall univ
    rw [Measure.smul_apply, smul_eq_mul] at h
    rw [hb, hsm, show 3 * m = m + d by dsimp [d]; omega, pow_add]
    calc
      _ = 2 ^ m * 2 ^ d * (a * chartBall q (r / 2) univ) := by ac_rfl
      _ ≤ _ := mul_le_mul_right h _
  have hcapL : cap q (3 * r) ≤ b • chartBall q (3 * r) := hlupp
  have hboundL : a⁻¹ * cap q (3 * r) univ ≤
      (2 ^ m * 3 ^ d) * chartBall q r univ := by
    have h := hcapL univ
    rw [Measure.smul_apply, smul_eq_mul, hb, hlm] at h
    calc
      _ ≤ a⁻¹ * ((2 ^ m * a) * (3 ^ d * chartBall q r univ)) := mul_le_mul_right h _
      _ = _ := by
        rw [show a⁻¹ * ((2 ^ m * a) * (3 ^ d * chartBall q r univ)) =
          (a⁻¹ * a) * (2 ^ m * 3 ^ d * chartBall q r univ) by ac_rfl,
          ENNReal.inv_mul_cancel ha hat, one_mul]
  have hlarge' : chartBall q r ≤ a⁻¹ • cap q (3 * r) := by
    have h := smul_le_smul_left a⁻¹ hlarge
    rw [smul_smul, ENNReal.inv_mul_cancel ha hat, one_smul] at h
    exact h
  dsimp only
  rw [← normalize_cap, ← normalize_chartBall, ← normalize_cap]
  exact ⟨normalize_le_of_mass_le hsupp (hcap0 r hr) (hcapt r)
      (chartBall_mass_pos q hr) (chartBall_mass_finite q r) hboundS,
    normalize_le_of_mass_le hlarge' (chartBall_mass_pos q hr) (chartBall_mass_finite q r)
      (hcap0 (3 * r) (by positivity)) (hcapt _) hboundL⟩

end

end SigmaModel.BallPoincare
