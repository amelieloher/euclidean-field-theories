module

public import SigmaModel.Proofs.Drift.MeanDirection.Disintegration

/-!
# DriftMeanDirection (L2503–L2511)

Spherical caps give the mean-direction change of variables. Multiplying by the square of each
positive height cancels the singularity of hemisphere area in the transverse coordinates.
Testing the cap limit against bounded continuous functions identifies finite measures.
Removing the height weights gives the formula and integrability for bounded measurable tests.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace SigmaModel

noncomputable section

namespace DriftMeanCoordinates

private theorem integrable_realDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w : X → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    Integrable f (μ.withDensity (fun x => ENNReal.ofReal (w x))) ↔
      Integrable (fun x => f x * w x) μ := by
  have hwm : Measurable (fun x => ENNReal.ofReal (w x)) := ENNReal.measurable_ofReal.comp hw
  rw [integrable_withDensity_iff hwm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

private theorem integral_weighted_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {w : X → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {T : X → Y} (hT : Measurable T) {f : Y → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂(μ.withDensity (fun x => ENNReal.ofReal (w x))).map T) =
      ∫ x, f (T x) * w x ∂μ := by
  rw [integral_map hT.aemeasurable hf.aestronglyMeasurable, integral_realDensity μ hw hw0]

private theorem integrable_weighted_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {w : X → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {T : X → Y} (hT : Measurable T) {f : Y → ℝ} (hf : Measurable f) :
    Integrable f ((μ.withDensity (fun x => ENNReal.ofReal (w x))).map T) ↔
      Integrable (fun x => f (T x) * w x) μ :=
  (integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable).trans
    (integrable_realDensity μ hw hw0 (f ∘ T))

private theorem disintegrate_finite {Q A Z Y : Type*}
    [MeasurableSpace Q] [MeasurableSpace A] [MeasurableSpace Z]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    (μ : Measure Q) (σ : Measure A) (νz : Measure Z) [SFinite σ] [SFinite νz]
    (c : ℝ) (hc : 0 < c) {w : Q → ℝ} {v : A × Z → ℝ}
    (hw : Measurable w) (hv : Measurable v) (hw0 : ∀ q, 0 ≤ w q) (hv0 : ∀ p, 0 ≤ v p)
    (hwi : Integrable w μ) (hvi : Integrable v (σ.prod νz))
    {S : Q → Y} {T : A × Z → Y} (hS : Measurable S) (hT : Measurable T)
    (h : ∀ F : BoundedContinuousFunction Y ℝ, Measurable F →
      (∫ q, F (S q) * w q ∂μ) = c * ∫ a, (∫ z, F (T (a, z)) * v (a, z) ∂νz) ∂σ) :
    (μ.withDensity (fun q => ENNReal.ofReal (w q))).map S =
      ENNReal.ofReal c • ((σ.prod νz).withDensity (fun p => ENNReal.ofReal (v p))).map T := by
  have : IsFiniteMeasure (μ.withDensity (fun q => ENNReal.ofReal (w q))) :=
    isFiniteMeasure_withDensity_ofReal hwi.2
  have : IsFiniteMeasure ((σ.prod νz).withDensity (fun p => ENNReal.ofReal (v p))) :=
    isFiniteMeasure_withDensity_ofReal hvi.2
  have : IsFiniteMeasure
      (ENNReal.ofReal c • ((σ.prod νz).withDensity (fun p => ENNReal.ofReal (v p))).map T) :=
    ⟨by
      rw [Measure.smul_apply]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hF : Measurable F := F.continuous.measurable
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    integral_weighted_map μ hw hw0 hS hF, integral_weighted_map _ hv hv0 hT hF]
  have hprod : Integrable (fun p => F (T p) * v p) (σ.prod νz) := by
    refine (hvi.const_mul ‖F‖).mono' ((hF.comp hT).mul hv).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hv0 p)]
    exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (hv0 p)
  rw [integral_prod _ hprod]
  exact h F hF

private theorem transfer_weighted_tests (I : Type*) [Fintype I] [Zero I] [DecidableEq I] (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (I → Amb (d + 1)) → ℝ, Measurable f →
      Integrable (fun q => f (ambient q) * meanWeight (ambient q)) (productUnif I (d + 1)) →
      Integrable (fun p : Sph (d + 1) × Free I d =>
        f (rotatedChart p.1 (gauge p.2)) * sliceDensity p.2)
        ((sphUnif (d + 1)).prod volume) ∧
      (∫ q, f (ambient q) * meanWeight (ambient q) ∂productUnif I (d + 1)) =
        c * ∫ p : Sph (d + 1) × Free I d,
          f (rotatedChart p.1 (gauge p.2)) * sliceDensity p.2 ∂(sphUnif (d + 1)).prod volume := by
  obtain ⟨c, hc, h⟩ := continuous_test_formula I d
  have : IsProbabilityMeasure (sphUnif (d + 1)) := isProbabilityMeasure_sphUnif (by omega)
  have : IsFiniteMeasure (productUnif I (d + 1)) := by unfold productUnif; infer_instance
  let μ := productUnif I (d + 1)
  let ν := (sphUnif (d + 1)).prod (volume : Measure (Free I d))
  let w := fun q : Config I (d + 1) => meanWeight (ambient q)
  let v := fun p : Sph (d + 1) × Free I d => sliceDensity p.2
  let T := fun p : Sph (d + 1) × Free I d => rotatedChart p.1 (gauge p.2)
  let U : Sph (d + 1) × Free I d → Sph (d + 1) × (I → Amb d) :=
    fun p => (p.1, gauge p.2)
  have hGauge : Measurable (fun p : Sph (d + 1) × Free I d => gauge p.2) :=
    (continuous_gauge (I := I) (d := d)).measurable.comp measurable_snd
  have hU : Measurable U := measurable_fst.prodMk hGauge
  have hR : Measurable (fun p : Sph (d + 1) × (I → Amb d) => rotatedChart p.1 p.2) :=
    measurable_rotatedChart
  have hT : Measurable T := by
    intro s hs
    exact hU (hR hs)
  have hw : Measurable w := measurable_meanWeight.comp measurable_ambient
  have hv : Measurable v := continuous_sliceDensity.measurable.comp measurable_snd
  have hw0 : ∀ q, 0 ≤ w q := fun q => meanWeight_nonneg (ambient q)
  have hv0 : ∀ p, 0 ≤ v p := fun p => sliceDensity_nonneg p.2
  have hwi : Integrable w μ := (integrable_const (μ := μ) (1 : ℝ)).mono'
    hw.aestronglyMeasurable (Eventually.of_forall fun q =>
      (Real.norm_of_nonneg (hw0 q)).trans_le (meanWeight_le_one q))
  have hvi : Integrable v ν := by
    simpa only [one_mul] using
      (integrable_const (μ := sphUnif (d + 1)) (1 : ℝ)).mul_prod
        (integrable_sliceDensity (I := I) (d := d))
  let μ' := μ.withDensity (fun q => ENNReal.ofReal (w q))
  let ν' := ν.withDensity (fun p => ENNReal.ofReal (v p))
  have hmap : μ'.map ambient = ENNReal.ofReal c • ν'.map T :=
    disintegrate_finite μ (sphUnif (d + 1)) volume c hc hw hv hw0 hv0 hwi hvi
      measurable_ambient hT (fun F _ => h F)
  refine ⟨c, hc, fun f hf hi => ?_⟩
  have hfi : Integrable f (μ'.map ambient) :=
    (integrable_weighted_map μ hw hw0 measurable_ambient hf).mpr hi
  rw [hmap] at hfi
  have hfi' := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hc)
    ENNReal.ofReal_ne_top).mp hfi
  refine ⟨(integrable_weighted_map ν hv hv0 hT hf).mp hfi', ?_⟩
  have he := congrArg (fun m : Measure (I → Amb (d + 1)) => ∫ x, f x ∂m) hmap
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    integral_weighted_map μ hw hw0 measurable_ambient hf,
    integral_weighted_map ν hv hv0 hT hf] at he
  exact he

private theorem meanWeight_pos {I : Type*} [Fintype I] [Zero I] {d : ℕ}
    (q : Config I (d + 1))
    (hq : ∀ x, 0 < inner ℝ (∑ y, (q y : Amb (d + 1))) (q x : Amb (d + 1))) :
    0 < meanWeight (ambient q) := by
  let : Nonempty I := ⟨0⟩
  have hc : 0 < (Fintype.card I : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hp (x : I) : 0 < inner ℝ (mean (ambient q)) (q x : Amb (d + 1)) := by
    rw [mean, real_inner_smul_left]
    exact mul_pos hc (hq x)
  have hm : 0 < ‖mean (ambient q)‖ := by
    apply norm_pos_iff.mpr
    intro h
    simpa [h] using hp 0
  apply mul_pos (pow_pos hm _)
  apply Finset.prod_pos
  intro x _
  have hx : 0 < inner ℝ (meanDir (ambient q)) (ambient q x) := by
    rw [meanDir, real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hm) (hp x)
  rw [max_eq_right hx.le]
  exact pow_pos hx _

private theorem slice_weight {I : Type*} [Fintype I] [Zero I] [DecidableEq I] {d : ℕ}
    (a : Sph (d + 1)) (z : Free I d) (hz : ∀ x, ‖gauge z x‖ < 1) :
    meanWeight (rotatedChart a (gauge z)) =
      chartMeanHeight (gauge z) ^ 3 * chartHeightProd (gauge z) ^ 2 := by
  let h := chartMeanHeight (gauge z)
  have hp : 0 < h := chartMeanHeight_pos _ hz
  have hm : mean (rotatedChart a (gauge z)) = h • (a : Amb (d + 1)) := by
    change mean (fun x => rotation a (chartField (gauge z) x)) = _
    rw [mean_rotate, mean_chartField_gauge, map_smul, rotation_pole]
  have hnorm : ‖mean (rotatedChart a (gauge z))‖ = h := by
    rw [hm, norm_smul, Real.norm_of_nonneg hp.le, Bg.Shortest.norm_spin, mul_one]
  have hd : meanDir (rotatedChart a (gauge z)) = (a : Amb (d + 1)) := by
    rw [meanDir, hnorm, hm, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  have hW : hemisphereWeight (a : Amb (d + 1)) (rotatedChart a (gauge z)) =
      chartHeightProd (gauge z) ^ 2 := by
    simp only [hemisphereWeight, rotatedChart, chartField, ← rotation_pole a,
      LinearIsometryEquiv.inner_map_map, inner_pole, chart_first,
      show ∀ x, max 0 (Real.sqrt (1 - ‖gauge z x‖ ^ 2)) = height (gauge z x) from
        fun x => max_eq_right (height_nonneg (gauge z x)),
      chartHeightProd, Finset.prod_pow]
  rw [meanWeight, hnorm, hd, hW]

private theorem chartWeight_site {d s : ℕ} [NeZero s] (u : Site s s → Amb d) :
    driftMeanChartWeight u = (chartHeightProd u)⁻¹ * chartMeanHeight u ^ d := by
  simp [driftMeanChartWeight, chartHeightProd, chartMeanHeight, height, Finset.prod_inv_distrib,
    Fintype.card_prod, ZMod.card, pow_two]

end DriftMeanCoordinates

open DriftMeanCoordinates in
theorem DriftMeanDirection.proof : DriftMeanDirection.Stmt := by
  classical
  intro d s _ _ _
  obtain ⟨c, hc, h⟩ := transfer_weighted_tests (Site s s) d
  refine ⟨c, hc, fun f hf hbounded hinv hsupport => ?_⟩
  let μ := productUnif (Site s s) (d + 1)
  let σ := sphUnif (d + 1)
  have : IsProbabilityMeasure σ := isProbabilityMeasure_sphUnif (by omega)
  have : IsFiniteMeasure μ := by unfold μ productUnif; infer_instance
  let F := fun q => f q / meanWeight q
  have hF : Measurable F := hf.div measurable_meanWeight
  have hleft (q : Config (Site s s) (d + 1)) : F (ambient q) * meanWeight (ambient q) =
      f (ambient q) := by
    by_cases hq : ∀ x, 0 < inner ℝ (∑ y, (q y : Amb (d + 1))) (q x : Amb (d + 1))
    · exact div_mul_cancel₀ _ (meanWeight_pos q hq).ne'
    · obtain ⟨x, hx⟩ := not_forall.mp hq
      have hz : f (ambient q) = 0 := hsupport q ⟨x, le_of_not_gt hx⟩
      simp [F, hz]
  obtain ⟨B, hB⟩ := hbounded
  have hi : Integrable (fun q => f (ambient q)) μ :=
    (integrable_const (μ := μ) B).mono' (hf.comp measurable_ambient).aestronglyMeasurable
      (Eventually.of_forall fun q => hB (ambient q))
  obtain ⟨hip, he⟩ := h F hF (hi.congr (Eventually.of_forall fun q => (hleft q).symm))
  let g := fun z : Free (Site s s) d =>
    if ∀ x, ‖driftMeanGauge z x‖ < 1 then
      f (fun x => driftChart (driftMeanGauge z x)) * driftMeanChartWeight (driftMeanGauge z)
    else 0
  have hright (a : Sph (d + 1)) (z : Free (Site s s) d) :
      F (rotatedChart a (gauge z)) * sliceDensity z = g z := by
    by_cases hz : ∀ x, ‖gauge z x‖ < 1
    · let q : Config (Site s s) (d + 1) := fun x => ⟨driftChart (gauge z x), by
        simpa [Metric.mem_sphere, dist_zero_right] using chart_norm (gauge z x) (hz x).le⟩
      have hfq : f (rotatedChart a (gauge z)) = f (chartField (gauge z)) := hinv (rotation a) q
      have hp : 0 < chartMeanHeight (gauge z) := chartMeanHeight_pos _ hz
      have hprod : 0 < chartHeightProd (gauge z) := Finset.prod_pos fun x _ =>
        (height_pos_iff _).mpr (hz x)
      simp only [g, ← gauge_site, ite_eq_left hz, chartWeight_site, F, slice_weight a z hz, hfq,
        sliceDensity]
      change f (chartField _) / _ * _ = f (chartField _) * _
      rw [pow_add]
      field_simp [hp.ne', hprod.ne']
    · have hez : ∃ x, 1 ≤ ‖gauge z x‖ := by simpa [not_forall, not_lt] using hz
      have hz' : ¬ ∀ x, ‖driftMeanGauge z x‖ < 1 := by
        rw [← gauge_site]
        exact hz
      rw [show g z = 0 from ite_eq_right hz']
      simp only [sliceDensity, chartHeightProd_zero _ hez, mul_zero]
  have hgi : Integrable g := by
    have hae := hip.prod_right_ae
    exact hae.exists.elim fun a ha =>
      ha.congr (Eventually.of_forall (hright a))
  refine ⟨hgi, ?_⟩
  change (∫ q, f (ambient q) ∂μ) = c * ∫ z, g z
  have he' : (∫ q, f (ambient q) ∂μ) =
      c * ∫ p : Sph (d + 1) × Free (Site s s) d, g p.2 ∂σ.prod volume := by
    simpa only [hleft, hright] using he
  rw [he', integral_prod _ (hip.congr (Eventually.of_forall fun p => hright p.1 p.2))]
  change c * (∫ _ : Sph (d + 1), (∫ z, g z) ∂σ) = _
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

end

end SigmaModel



