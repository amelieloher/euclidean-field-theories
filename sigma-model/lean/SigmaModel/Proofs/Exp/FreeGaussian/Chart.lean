module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Bg.Gauss.Sphere.GraphArea
import SigmaModel.Proofs.Obs.Gaussian.Coordinates
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The chart factor for `FreeGaussianIntegral` (L1421–L1425, L1499)

The squared-chord test bounds the graph Jacobian on the support of the integrand.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FreeGaussian

theorem chart_parent_inner {n : ℕ} (T : Sph n) (z : Amb n) :
    inner ℝ (T : Amb n) (chartSpin T z : Amb n) =
      if ‖tang (T : Amb n) z‖ ≤ 1 then √(1 - ‖tang (T : Amb n) z‖ ^ 2) else -1 := by
  have hT : ‖(T : Amb n)‖ = 1 := by simp
  have hp : inner ℝ (T : Amb n) (tang (T : Amb n) z) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (GaussianCoordinates.tang_mem T z)
  by_cases hz : ‖tang (T : Amb n) z‖ ≤ 1
  · rw [chartSpin, dite_eq_left hz, ite_eq_left hz]
    simp [inner_add_right, inner_smul_right, hT, hp]
  · rw [chartSpin, dite_eq_right hz, ite_eq_right hz]
    change inner ℝ (T : Amb n) (-(T : Amb n)) = _
    simp [hT]

theorem inner_gt_half_of_chord {n : ℕ} (T q : Sph n)
    (hq : ‖(q : Amb n) - T‖ ^ 2 < 1) : 1 / 2 < inner ℝ (T : Amb n) (q : Amb n) := by
  have hT : ‖(T : Amb n)‖ = 1 := by simp
  have hq' : ‖(q : Amb n)‖ = 1 := by simp
  rw [norm_sub_sq_real, hT, hq', real_inner_comm] at hq
  linarith

theorem chart_tangent_coord {n : ℕ} (T : Sph n) (z : Amb n)
    (hq : ‖(chartSpin T z : Amb n) - T‖ ^ 2 < 1) :
    ‖tang (T : Amb n) z‖ < 1 ∧
      tang (T : Amb n) (chartSpin T z : Amb n) = tang (T : Amb n) z := by
  have hh := inner_gt_half_of_chord T (chartSpin T z) hq
  rw [chart_parent_inner] at hh
  have hle : ‖tang (T : Amb n) z‖ ≤ 1 := by
    by_contra hn
    rw [ite_eq_right hn] at hh
    linarith
  have hlt : ‖tang (T : Amb n) z‖ < 1 := by
    refine lt_of_le_of_ne hle fun he => ?_
    rw [ite_eq_left hle, he] at hh
    norm_num at hh
  have hT : ‖(T : Amb n)‖ = 1 := by simp
  refine ⟨hlt, ?_⟩
  rw [chartSpin, dite_eq_left hle]
  change tang (T : Amb n) (√(1 - ‖tang (T : Amb n) z‖ ^ 2) • (T : Amb n) +
    tang (T : Amb n) z) = _
  rw [← GaussianCoordinates.tang_apply, map_add, map_smul]
  have hz := GaussianCoordinates.tang_eq_self T ⟨_, GaussianCoordinates.tang_mem T z⟩
  have ht : tangL (T : Amb n) (T : Amb n) = 0 := by
    simp [GaussianCoordinates.tang_apply, tang, hT]
  rw [ht, smul_zero, zero_add, GaussianCoordinates.tang_apply]
  exact hz

theorem project_tangent {n : ℕ} (T : Sph n) (z : Bg.SpinTangent T) :
    tang (T : Amb n) (z : Amb n) = z := by
  have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  simp [tang, hz]

theorem measurable_chartSpin {n : ℕ} (T : Sph n) : Measurable (chartSpin T) := by
  have hp : Continuous (tang (T : Amb n)) := (tangL (T : Amb n)).continuous
  have h (z : Amb n) : (chartSpin T z : Amb n) =
      if ‖tang (T : Amb n) z‖ ≤ 1 then
        √(1 - ‖tang (T : Amb n) z‖ ^ 2) • (T : Amb n) + tang (T : Amb n) z else -T := by
    by_cases hz : ‖tang (T : Amb n) z‖ ≤ 1
    · rw [chartSpin, dite_eq_left hz, ite_eq_left hz]
    · rw [chartSpin, dite_eq_right hz, ite_eq_right hz]
      rfl
  have hm : Measurable (fun z : Amb n => (chartSpin T z : Amb n)) := by
    simp_rw [h]
    exact ((((continuous_const.sub (hp.norm.pow 2)).sqrt.smul continuous_const).add
      hp).measurable.piecewise (measurableSet_le hp.norm.measurable measurable_const)
        measurable_const)
  exact hm.subtype_mk


noncomputable def chartDensity {n : ℕ} (T : Sph n) (z : Bg.SpinTangent T) : ℝ :=
  if ‖z‖ < 1 then (√(1 - ‖z‖ ^ 2))⁻¹ else 0

theorem chartDensity_nonneg {n : ℕ} (T : Sph n) (z : Bg.SpinTangent T) :
    0 ≤ chartDensity T z := by
  unfold chartDensity
  split <;> positivity

theorem measurable_chartDensity {n : ℕ} (T : Sph n) : Measurable (chartDensity T) := by
  unfold chartDensity
  exact Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
    (by fun_prop) measurable_const

theorem chartJ0_pos {n : ℕ} (hn : 0 < n) : 0 < chartJ0 n := by
  unfold chartJ0 Measure.real
  exact inv_pos.mpr (ENNReal.toReal_pos (sphere_measure_ne_zero hn) (measure_ne_top _ _))

private theorem chart_site_density {n : ℕ} (hn : 0 < n) (T : Sph n) :
    ((volume : Measure (Bg.SpinTangent T)).restrict (Metric.ball 0 1)).withDensity
      (fun z => ((volume : Measure (Amb n)).toSphere univ)⁻¹ *
        ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) =
    volume.withDensity (fun z => ENNReal.ofReal (chartJ0 n * chartDensity T z)) := by
  rw [← withDensity_indicator Metric.isOpen_ball.measurableSet]
  congr 1
  funext z
  by_cases hz : ‖z‖ < 1
  · have hb : z ∈ Metric.ball 0 1 := by simpa using hz
    rw [indicator_of_mem hb, chartDensity, ite_eq_left hz, ENNReal.ofReal_mul (chartJ0_pos hn).le]
    congr 1
    rw [chartJ0, Measure.real, ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos (sphere_measure_ne_zero hn) (measure_ne_top _ _)),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have hb : z ∉ Metric.ball (0 : Bg.SpinTangent T) 1 := by simpa using hz
    rw [indicator_of_notMem hb, chartDensity, ite_eq_right hz, mul_zero, ENNReal.ofReal_zero]

private theorem integrable_chartDensity {n : ℕ} (hn : 0 < n) (T : Sph n) :
    Integrable (fun z => chartJ0 n * chartDensity T z) volume := by
  let d := fun z : Bg.SpinTangent T => chartJ0 n * chartDensity T z
  have hm : Measurable d := measurable_const.mul (measurable_chartDensity T)
  have h := Bg.SphereGraphArea.map_restrict_graph T
  rw [chart_site_density hn T] at h
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  have hfinite := measure_ne_top (((sphUnif n).restrict
      {q : Sph n | 0 < inner ℝ (T : Amb n) (q : Amb n)}).map
      (Subtype.val : Sph n → Amb n)) univ
  rw [h, Measure.map_apply (Bg.SphereGraphArea.continuous_spinGraphChart T).measurable
    MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ] at hfinite
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hd (z : Bg.SpinTangent T) : 0 ≤ d z :=
    mul_nonneg (chartJ0_pos hn).le (chartDensity_nonneg T z)
  change (∫⁻ z, ‖d z‖ₑ) < ∞
  simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hd _)]
  simpa only [d, Measure.restrict_univ] using lt_top_iff_ne_top.mpr hfinite

private theorem pi_real_density {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, MeasurableSpace (E i)] (μ : (i : ι) → Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (d : (i : ι) → E i → ℝ) (hi : ∀ i, Integrable (d i) (μ i))
    (hn : ∀ i x, 0 ≤ d i x) :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (d i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, d i (x i))) := by
  let (i : ι) : IsFiniteMeasure ((μ i).withDensity (fun x => ENNReal.ofReal (d i x))) :=
    isFiniteMeasure_withDensity_ofReal (hi i).2
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi countable_univ fun i _ => hs i),
    Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  have hi' := Integrable.fintype_prod_dep (f := d) (fun i => (hi i).restrict (s := s i))
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hn i (x i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hn i)]
  exact Finset.prod_congr rfl fun i _ =>
    ofReal_integral_eq_lintegral_ofReal (hi i).restrict (ae_of_all _ (hn i))


variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
  (η : Config (X.fixed B m) n)

open Classical in
noncomputable def chartFromAmbient (z : X.free B m → Amb n) : Config G n :=
  fun x => if h : x ∈ X.free B m then chartSpin (X.parent V x) (z ⟨x, h⟩)
    else X.withFixed B m V η x

theorem measurable_chartFromAmbient : Measurable (chartFromAmbient X B m V η) := by
  classical
  apply Measurable.of_eval
  intro x
  unfold chartFromAmbient
  split
  · exact (measurable_chartSpin _).comp (measurable_pi_apply _)
  · exact measurable_const

noncomputable def chartJac (q : Config G n) : ℝ :=
  ∏ x ∈ X.free B m, (inner ℝ (X.parent V x : Amb n) (q x))⁻¹

noncomputable def chartTest (Φ : Config G n → 𝕜) (z : X.free B m → Amb n) : 𝕜 :=
  Φ (chartFromAmbient X B m V η z) * (chartJac X B m V (chartFromAmbient X B m V η z) : 𝕜)

theorem chartTest_measurable (Φ : Config G n → 𝕜) (hΦ : Measurable Φ) :
    Measurable (chartTest X B m V η Φ) := by
  unfold chartTest chartJac
  refine (hΦ.comp (measurable_chartFromAmbient X B m V η)).mul
    (RCLike.continuous_ofReal.measurable.comp ?_)
  exact Finset.measurable_prod _ fun x _ =>
    (continuous_const.inner continuous_subtype_val).measurable.inv.comp
      ((measurable_pi_apply x).comp (measurable_chartFromAmbient X B m V η))

theorem chartTest_bound (Φ : Config G n → 𝕜) (hΦ : ∃ C, ∀ q, ‖Φ q‖ ≤ C)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ x ∈ X.free B m, X.turnSq V q x < 1) :
    ∃ C, ∀ z, ‖chartTest X B m V η Φ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hΦ
  refine ⟨max C 0 * 2 ^ (X.free B m).card, fun z => ?_⟩
  let q := chartFromAmbient X B m V η z
  by_cases h : Φ q = 0
  · simp [chartTest, q, h]
  · have hi (x : G) (hx : x ∈ X.free B m) :
        1 / 2 < inner ℝ (X.parent V x : Amb n) (q x) :=
      inner_gt_half_of_chord _ _ (hcap q h x hx)
    have hJ : |chartJac X B m V q| ≤ 2 ^ (X.free B m).card := by
      rw [chartJac, Finset.abs_prod, ← Finset.prod_const]
      apply Finset.prod_le_prod₀
      · exact fun _ _ => abs_nonneg _
      · intro x hx
        rw [abs_of_pos (inv_pos.mpr (by linarith [hi x hx]))]
        rw [inv_le_iff_one_le_mul₀ (by linarith [hi x hx])]
        linarith [hi x hx]
    rw [chartTest, norm_mul, RCLike.norm_ofReal]
    exact mul_le_mul ((hC q).trans (le_max_left _ _)) hJ (abs_nonneg _) (le_max_right _ _)

theorem chartMeasure_density (hn : 0 < n) :
    X.chartMeasure B m V =
      volume.withDensity (fun z : TangentFields (fun x : X.free B m => X.parent V x) =>
        ENNReal.ofReal (∏ x : X.free B m, chartJ0 n * chartDensity (X.parent V x) (z x))) := by
  unfold StepOn.chartMeasure
  simp_rw [chart_site_density hn]
  rw [volume_pi]
  exact pi_real_density _ _ (fun x => integrable_chartDensity hn (X.parent V x))
    (fun x z => mul_nonneg (chartJ0_pos hn).le (chartDensity_nonneg (X.parent V x) z))

theorem chart_density_on_cap (Φ : Config G n → 𝕜)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ x ∈ X.free B m, X.turnSq V q x < 1)
    (z : TangentFields (fun x : X.free B m => X.parent V x)) :
    let q := X.chartConfig B m V η z
    (∏ x : X.free B m, chartJ0 n * chartDensity (X.parent V x) (z x) : ℝ) • Φ q =
      (chartJ0 n ^ (X.free B m).card : ℝ) • chartTest X B m V η Φ (fun x => (z x : Amb n)) := by
  classical
  intro q
  have hq : chartFromAmbient X B m V η (fun x => (z x : Amb n)) = q := rfl
  rw [chartTest, hq]
  by_cases h : Φ q = 0
  · simp [h]
  have hx (x : X.free B m) : q x = chartSpin (X.parent V x) (z x : Amb n) := by
    simp [q, StepOn.chartConfig, x.property]
  have hd (x : X.free B m) :
      chartDensity (X.parent V x) (z x) =
        (inner ℝ (X.parent V x : Amb n) (q x))⁻¹ := by
    have hc := hcap q h x x.property
    rw [StepOn.turnSq, hx] at hc
    have hz := (chart_tangent_coord _ _ hc).1
    rw [project_tangent] at hz
    have hz' : ‖z x‖ < 1 := hz
    rw [chartDensity, ite_eq_left hz', hx, chart_parent_inner, project_tangent, ite_eq_left hz.le]
    rfl
  simp only [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    chartJac, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
  rw [Finset.prod_coe_sort (X.free B m) (fun x => (inner ℝ (X.parent V x : Amb n) (q x))⁻¹)]
  ring

end SigmaModel.FreeGaussian



