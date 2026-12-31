module

public import SigmaModel.Proofs.Drift.MeanDirection.Coordinates
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Hemisphere integration for the mean-direction formula (L2503–L2511) -/

public section

open MeasureTheory Set Metric Filter
open scoped BigOperators ENNReal

namespace SigmaModel.DriftMeanCoordinates

noncomputable section

@[expose] def height {d : ℕ} (u : Amb d) : ℝ := Real.sqrt (1 - ‖u‖ ^ 2)

theorem continuous_height {d : ℕ} : Continuous (@height d) := by unfold height; fun_prop

theorem height_nonneg {d : ℕ} (u : Amb d) : 0 ≤ height u := Real.sqrt_nonneg _

theorem height_le_one {d : ℕ} (u : Amb d) : height u ≤ 1 := by
  rw [height, Real.sqrt_le_left zero_le_one]
  nlinarith [sq_nonneg ‖u‖]

theorem height_pos_iff {d : ℕ} (u : Amb d) : 0 < height u ↔ ‖u‖ < 1 := by
  rw [height, Real.sqrt_pos]
  constructor <;> intro h <;> nlinarith [norm_nonneg u]

theorem height_eq_zero {d : ℕ} (u : Amb d) (hu : 1 ≤ ‖u‖) : height u = 0 :=
  le_antisymm (le_of_not_gt fun h => (not_lt_of_ge hu) ((height_pos_iff u).mp h))
    (height_nonneg u)

theorem integrable_height (d : ℕ) : Integrable (@height d) := by
  have : IsFiniteMeasure ((volume : Measure (Amb d)).restrict (ball 0 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h := (integrable_const (μ := (volume : Measure (Amb d)).restrict (ball 0 1)) (1 : ℝ))
  have hi : IntegrableOn (@height d) (ball 0 1) :=
    h.mono' continuous_height.measurable.aestronglyMeasurable
      (Eventually.of_forall fun u => (Real.norm_of_nonneg (height_nonneg u)).trans_le
        (height_le_one u))
  refine (hi.integrable_indicator measurableSet_ball).congr (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ ball (0 : Amb d) 1
  · simp [hu]
  · rw [indicator_of_notMem hu, height_eq_zero]
    simpa [mem_ball, dist_zero_right] using hu

def sphereFactor (d : ℕ) : ℝ≥0∞ :=
  ((volume : Measure (Amb (d + 1))).toSphere univ)⁻¹

theorem sphereFactor_pos (d : ℕ) : 0 < (sphereFactor d).toReal := by
  have ht : (volume : Measure (Amb (d + 1))).toSphere univ < ∞ := measure_lt_top _ _
  have hz : (volume : Measure (Amb (d + 1))).toSphere univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact mul_ne_zero (by positivity) (measure_ball_pos _ _ zero_lt_one).ne'
  rw [sphereFactor, ENNReal.toReal_inv]
  exact inv_pos.mpr (ENNReal.toReal_pos hz ht.ne)

private theorem map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {g : X → Y} {w : Y → ℝ≥0∞} (hg : Measurable g) (hw : Measurable w) :
    (μ.map g).withDensity w = (μ.withDensity (w ∘ g)).map g := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hg hs, withDensity_apply _ (hs.preimage hg),
    ← lintegral_indicator hs, lintegral_map (hw.indicator hs) hg,
    ← lintegral_indicator (hs.preimage hg)]
  rfl

private theorem density_eq_of_zero_off {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) {w : X → ℝ≥0∞}
    (h : ∀ x ∉ s, w x = 0) : (μ.restrict s).withDensity w = μ.withDensity w := by
  ext t ht
  rw [withDensity_apply _ ht, withDensity_apply _ ht, Measure.restrict_restrict ht,
    ← lintegral_indicator (ht.inter hs), ← lintegral_indicator ht]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · by_cases ht' : x ∈ t
    · rw [indicator_of_mem (show x ∈ t ∩ s from ⟨ht', hx⟩), indicator_of_mem ht']
    · rw [indicator_of_notMem (show x ∉ t ∩ s from fun h => ht' h.1), indicator_of_notMem ht']
  · simp [indicator, hx, h x hx]

@[expose] def spinHeight {d : ℕ} (v : Amb (d + 1)) : ℝ := max 0 (v 0) ^ 2

private theorem spinHeight_measurable {d : ℕ} : Measurable (@spinHeight d) := by
  unfold spinHeight
  fun_prop [continuous_coord]

private theorem map_weighted_sphere (d : ℕ) :
    ((sphUnif (d + 1)).withDensity
      (fun q => ENNReal.ofReal (spinHeight (q : Amb (d + 1))))).map Subtype.val =
    ((sphereFactor d • (volume : Measure (Amb d))).withDensity
      (fun u => ENNReal.ofReal (height u))).map driftChart := by
  let H : Set (Sph (d + 1)) := {q | 0 < (q : Amb (d + 1)) 0}
  let B : Set (Amb d) := ball 0 1
  let L := tangentEquiv d
  let η := (volume : Measure (Amb d)).restrict B
  have hH : MeasurableSet H :=
    measurableSet_lt measurable_const ((continuous_coord 0).measurable.comp measurable_subtype_coe)
  have hB : L ⁻¹' ball 0 1 = B := by ext u; simp [B, mem_ball, dist_zero_right]
  have hvol : η.map L = (volume : Measure (Bg.SpinTangent (pole d))).restrict (ball 0 1) := by
    have hpres := L.measurePreserving.restrict_preimage (measurableSet_ball (x := 0) (ε := 1))
    rw [hB] at hpres
    exact hpres.map_eq
  let w : Bg.SpinTangent (pole d) → ℝ≥0∞ := fun u =>
    sphereFactor d * ENNReal.ofReal (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hm := Bg.SphereGraphArea.map_restrict_graph (pole d)
  simp only [inner_pole] at hm
  change ((sphUnif (d + 1)).restrict H).map Subtype.val =
    (((volume : Measure (Bg.SpinTangent (pole d))).restrict (ball 0 1)).withDensity w).map
      (Bg.spinGraphChart (pole d)) at hm
  let W : Amb (d + 1) → ℝ≥0∞ := ENNReal.ofReal ∘ spinHeight
  have hws : Measurable W := ENNReal.measurable_ofReal.comp spinHeight_measurable
  have hz : ∀ q : Sph (d + 1), q ∉ H → (W ∘ Subtype.val) q = 0 := by
    intro q hq
    have h : (q : Amb (d + 1)) 0 ≤ 0 := le_of_not_gt hq
    simp [W, spinHeight, max_eq_left h]
  change ((sphUnif (d + 1)).withDensity (W ∘ Subtype.val)).map Subtype.val = _
  rw [← density_eq_of_zero_off _ hH hz]
  rw [← map_density _ (g := (Subtype.val : Sph (d + 1) → Amb (d + 1)))
    measurable_subtype_coe hws, hm, ← hvol, map_density _ L.continuous.measurable hw,
    Measure.map_map (Bg.SphereGraphArea.continuous_spinGraphChart _).measurable
      L.continuous.measurable]
  have hcomp : Bg.spinGraphChart (pole d) ∘ L = driftChart := funext chart_tangent
  rw [hcomp, map_density _ continuous_chart.measurable hws,
    ← withDensity_mul _ (hw.comp L.continuous.measurable) (hws.comp continuous_chart.measurable),
    withDensity_smul_measure]
  congr 1
  have hmH : Measurable (fun u : Amb d => ENNReal.ofReal (height u)) :=
    ENNReal.measurable_ofReal.comp continuous_height.measurable
  rw [← withDensity_smul _ hmH]
  let V : Amb d → ℝ≥0∞ := fun u => sphereFactor d * ENNReal.ofReal (height u)
  have hV : ∀ u ∉ B, V u = 0 := by
    intro u hu
    have hn : 1 ≤ ‖u‖ := by simpa [B, mem_ball, dist_zero_right] using hu
    simp [V, height_eq_zero u hn]
  change η.withDensity _ = (volume : Measure (Amb d)).withDensity V
  rw [← density_eq_of_zero_off _ measurableSet_ball hV]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  apply lintegral_congr_ae
  have hs' : ∀ᵐ u ∂η.restrict s, u ∈ B :=
    ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_ball)
  filter_upwards [hs'] with u hu
  have hp := (height_pos_iff u).mpr (by simpa [B, mem_ball, dist_zero_right] using hu)
  have he : (height u)⁻¹ * height u ^ 2 = height u := by field_simp
  simp only [Function.comp_apply, Pi.mul_apply, w, W, V, L.norm_map]
  change (sphereFactor d * ENNReal.ofReal (height u)⁻¹) *
    ENNReal.ofReal (max 0 (height u) ^ 2) = _
  rw [max_eq_right hp.le, mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), he]

private theorem pi_withDensity_real {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (w : X → ℝ)
    (hi : Integrable w μ) (hn : ∀ x, 0 ≤ w x) :
    Measure.pi (fun _ : I => μ.withDensity (ENNReal.ofReal ∘ w)) =
      (Measure.pi (fun _ : I => μ)).withDensity (fun x => ENNReal.ofReal (∏ i, w (x i))) := by
  have : IsFiniteMeasure (μ.withDensity (ENNReal.ofReal ∘ w)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi countable_univ fun i _ => hs i),
    Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  have hi' : Integrable (fun x : I → X => ∏ i, w (x i)) (Measure.pi fun i => μ.restrict (s i)) :=
    Integrable.fintype_prod fun _ => hi.restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hn (x i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => hn x]
  congr 1
  funext i
  exact ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall hn)

theorem integral_realDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w : X → ℝ} (hwm : Measurable w) (hw : ∀ x, 0 ≤ w x) (F : X → ℝ) :
    (∫ x, F x ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) =
      ∫ x, F x * w x ∂μ := by
  have hmeas : Measurable (fun x => ENNReal.ofReal (w x)) := ENNReal.measurable_ofReal.comp hwm
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (hw x), smul_eq_mul, mul_comm]

private theorem map_weighted_sphere' (d : ℕ) :
    ((sphUnif (d + 1)).withDensity
      (fun q => ENNReal.ofReal (spinHeight (q : Amb (d + 1))))).map Subtype.val =
    ((volume : Measure (Amb d)).withDensity
      (fun u => ENNReal.ofReal ((sphereFactor d).toReal * height u))).map driftChart := by
  have hmH : Measurable (fun u : Amb d => ENNReal.ofReal (height u)) :=
    ENNReal.measurable_ofReal.comp continuous_height.measurable
  rw [map_weighted_sphere, withDensity_smul_measure, ← withDensity_smul _ hmH]
  have hsf : ENNReal.ofReal (sphereFactor d).toReal = sphereFactor d :=
    ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp (sphereFactor_pos d)).2.ne
  have he (u : Amb d) : sphereFactor d * ENNReal.ofReal (height u) =
      ENNReal.ofReal ((sphereFactor d).toReal * height u) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hsf]
  exact congrArg (fun w => ((volume : Measure (Amb d)).withDensity w).map driftChart) (funext he)

theorem integral_weighted_sphere {d : ℕ} (f : Amb (d + 1) → ℝ) (hf : Measurable f) :
    (∫ q : Sph (d + 1), f q * spinHeight (q : Amb (d + 1)) ∂sphUnif (d + 1)) =
      (sphereFactor d).toReal * ∫ u, f (driftChart u) * height u := by
  have hm := congrArg (fun μ : Measure (Amb (d + 1)) => ∫ v, f v ∂μ) (map_weighted_sphere d)
  have hl : Measurable (fun q : Sph (d + 1) => spinHeight (q : Amb (d + 1))) :=
    spinHeight_measurable.comp measurable_subtype_coe
  have hr : Measurable (@height d) := continuous_height.measurable
  rw [integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    integral_map continuous_chart.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_realDensity _ hl (fun _ => sq_nonneg _) (fun q => f q),
    integral_realDensity _ hr height_nonneg (fun u => f (driftChart u)),
    integral_smul_measure] at hm
  simpa only [smul_eq_mul] using hm

theorem spinHeight_eq {d : ℕ} (v : Amb (d + 1)) : spinHeight v = max 0 (v 0) ^ 2 := rfl

private theorem integrable_spinHeight (d : ℕ) :
    Integrable (fun q : Sph (d + 1) => spinHeight (q : Amb (d + 1))) (sphUnif (d + 1)) := by
  have : IsFiniteMeasure (sphUnif (d + 1)) := isFiniteMeasure_normalize _
  refine (integrable_const (μ := sphUnif (d + 1)) (1 : ℝ)).mono'
    (spinHeight_measurable.comp measurable_subtype_coe).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  have hq : ‖(q : Amb (d + 1))‖ = 1 := by simp
  have h0 : |(q : Amb (d + 1)) 0| ≤ 1 :=
    (PiLp.norm_apply_le (q : Amb (d + 1)) 0).trans (le_of_eq hq)
  rw [spinHeight_eq, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := max_le zero_le_one ((le_abs_self ((q : Amb (d + 1)) 0)).trans h0)
  nlinarith [le_max_left (0 : ℝ) ((q : Amb (d + 1)) 0)]

private theorem pi_map_weighted_sphere (I : Type*) [Fintype I] (d : ℕ) :
    ((productUnif I (d + 1)).withDensity
      (fun q => ENNReal.ofReal (∏ x, spinHeight (q x : Amb (d + 1))))).map
        (fun q x => (q x : Amb (d + 1))) =
    ((volume : Measure (I → Amb d)).withDensity
      (fun u => ENNReal.ofReal (∏ x, (sphereFactor d).toReal * height (u x)))).map
        (fun u x => driftChart (u x)) := by
  let a : Sph (d + 1) → ℝ := fun q => spinHeight (q : Amb (d + 1))
  let b : Amb d → ℝ := fun u => (sphereFactor d).toReal * height u
  let μ := (sphUnif (d + 1)).withDensity (ENNReal.ofReal ∘ a)
  let ν := (volume : Measure (Amb d)).withDensity (ENNReal.ofReal ∘ b)
  have hai : Integrable a (sphUnif (d + 1)) := integrable_spinHeight d
  have hbi : Integrable b := (integrable_height d).const_mul _
  have : IsFiniteMeasure (sphUnif (d + 1)) := isFiniteMeasure_normalize _
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hai.2
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hbi.2
  have hμ : Measure.pi (fun _ : I => μ) =
      (productUnif I (d + 1)).withDensity (fun q => ENNReal.ofReal (∏ x, a (q x))) :=
    pi_withDensity_real _ _ hai (fun _ => sq_nonneg _)
  have hν : Measure.pi (fun _ : I => ν) =
      (volume : Measure (I → Amb d)).withDensity (fun u => ENNReal.ofReal (∏ x, b (u x))) :=
    pi_withDensity_real _ _ hbi (fun u => mul_nonneg ENNReal.toReal_nonneg (height_nonneg u))
  change ((productUnif I (d + 1)).withDensity (fun q => ENNReal.ofReal (∏ x, a (q x)))).map
    (fun q x => (q x : Amb (d + 1))) =
      ((volume : Measure (I → Amb d)).withDensity (fun u => ENNReal.ofReal (∏ x, b (u x)))).map
        (fun u x => driftChart (u x))
  rw [← hμ, ← hν, Measure.pi_map_pi (fun _ => measurable_subtype_coe.aemeasurable),
    Measure.pi_map_pi (fun _ => continuous_chart.measurable.aemeasurable)]
  have h : μ.map (Subtype.val : Sph (d + 1) → Amb (d + 1)) = ν.map driftChart :=
    map_weighted_sphere' d
  simp_rw [h]

theorem integral_weighted_product {I : Type*} [Fintype I] {d : ℕ}
    (f : (I → Amb (d + 1)) → ℝ) (hf : Measurable f) :
    (∫ q : Config I (d + 1), f (fun x => q x) * ∏ x, max 0 ((q x : Amb (d + 1)) 0) ^ 2
      ∂productUnif I (d + 1)) =
      (sphereFactor d).toReal ^ Fintype.card I *
        ∫ u : I → Amb d, f (fun x => driftChart (u x)) * ∏ x, height (u x) := by
  let A := fun q : Config I (d + 1) => ∏ x, spinHeight (q x : Amb (d + 1))
  let B := fun u : I → Amb d => ∏ x, (sphereFactor d).toReal * height (u x)
  have hA : Measurable A := Finset.measurable_prod _ fun x _ =>
    spinHeight_measurable.comp (measurable_subtype_coe.comp (measurable_pi_apply x))
  have hB : Measurable B := Finset.measurable_prod _ fun x _ =>
    (continuous_height.measurable.comp (measurable_pi_apply x)).const_mul _
  have hco : Measurable (fun q : Config I (d + 1) => fun x => (q x : Amb (d + 1))) :=
    Measurable.of_eval fun x => measurable_subtype_coe.comp (measurable_pi_apply x)
  have hch : Measurable (fun u : I → Amb d => fun x => driftChart (u x)) :=
    Measurable.of_eval fun x => continuous_chart.measurable.comp (measurable_pi_apply x)
  have h := congrArg (fun m : Measure (I → Amb (d + 1)) => ∫ v, f v ∂m)
    (pi_map_weighted_sphere I d)
  rw [integral_map hco.aemeasurable hf.aestronglyMeasurable,
    integral_map hch.aemeasurable hf.aestronglyMeasurable] at h
  change (∫ q : Config I (d + 1), f (fun x => q x) ∂(productUnif I (d + 1)).withDensity
      (fun q => ENNReal.ofReal (A q))) =
    (∫ u : I → Amb d, f (fun x => driftChart (u x)) ∂(volume : Measure (I → Amb d)).withDensity
      (fun u => ENNReal.ofReal (B u))) at h
  rw [integral_realDensity _ hA (fun _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) _,
    integral_realDensity _ hB (fun u => Finset.prod_nonneg fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (height_nonneg (u x))) _] at h
  change (∫ q : Config I (d + 1), f (fun x => q x) * A q ∂productUnif I (d + 1)) = _
  rw [h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

end

end SigmaModel.DriftMeanCoordinates

