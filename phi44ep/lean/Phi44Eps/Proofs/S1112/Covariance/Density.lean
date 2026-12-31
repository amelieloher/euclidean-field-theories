module

public import Phi44Eps.Proofs.S1112.Covariance.Radial
import Phi44Eps.Proofs.Foundations.Integrals.HomogeneousMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The limit of the measures `𝓜_R` has the density `c |x|^{α-3}`

Paper `paper/phi44eps.tex`, lines 3891–3894. If the measures `𝓜_R` with weights `w ≥ 0` converge to `ρ` against `C_c(ℝ³)`, then `ρ(sB) = s^α ρ(B)`; if `ρ` is also invariant under orthogonal maps, it has the density
`c |x|^{α-3}` (`exists_density`). The scaling alone gives this density for the integrals of radial functions (`exists_radial_density`): the image of `ρ` under the norm is determined by the masses of the balls. So the sums of `w` over the balls `|x| ≤ R`, divided by `R^α`, converge to `c ∫_{|v| ≤ 1} |v|^{α-3} dv` (`tendsto_ball`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LimitCov

/-- The measures `μ R` converge to `ρ` against `C_c(ℝ³)`. -/
@[expose] def ConvergesCc (μ : ℝ → Measure Space) (ρ : Measure Space) : Prop :=
  ∀ ψ : Space → ℝ, IsCc ψ → Tendsto (fun R => ∫ z, ψ z ∂μ R) atTop (𝓝 (∫ z, ψ z ∂ρ))

theorem ext_of_isCc {ρ ρ' : Measure Space} [IsFiniteMeasureOnCompacts ρ] [IsFiniteMeasureOnCompacts ρ'] (h : ∀ ψ : Space → ℝ, IsCc ψ → ∫ z, ψ z ∂ρ = ∫ z, ψ z ∂ρ') : ρ = ρ' := by
  have h1 : IsLocallyFiniteMeasure ρ := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  have h2 : IsLocallyFiniteMeasure ρ' := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  exact Measure.ext_of_integral_eq_on_compactlySupported fun ψ => h ψ ⟨ψ.continuous, ψ.hasCompactSupport⟩

private theorem map_finite {ρ : Measure Space} [IsFiniteMeasureOnCompacts ρ] (e : Space ≃ₜ Space) : IsFiniteMeasureOnCompacts (ρ.map e) := by
  refine ⟨fun K hK => ?_⟩
  rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
  exact (e.isCompact_preimage.2 hK).measure_lt_top

theorem map_isometry_finite {ρ : Measure Space} [IsFiniteMeasureOnCompacts ρ] (O : Space ≃ₗᵢ[ℝ] Space) : IsFiniteMeasureOnCompacts (ρ.map O) := map_finite O.toHomeomorph

variable {ε : ℝ} {ρ : Measure Space} {w : Site → ℝ}

/-- `ρ(sB) = s^α ρ(B)` (line 3892). -/
theorem homogeneous [IsFiniteMeasureOnCompacts ρ] (hw : ∀ x, 0 ≤ w x) (h : ConvergesCc (fun R => latticeCov ε R w) ρ) {s : ℝ} (hs : 0 < s) {B : Set Space} (hB : MeasurableSet B) :
    ρ ((fun x => s • x) '' B) = ENNReal.ofReal (s ^ alphaExp ε) * ρ B := by
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')
  have h1 : IsFiniteMeasureOnCompacts (ρ.map e) := map_finite e
  have h2 : IsFiniteMeasureOnCompacts (ENNReal.ofReal (s ^ alphaExp ε) • ρ) := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  have key : ρ.map e = ENNReal.ofReal (s ^ alphaExp ε) • ρ := by
    refine ext_of_isCc fun ψ hψ => ?_
    have hψe : IsCc fun z => ψ (s⁻¹ • z) := ⟨hψ.1.comp (continuous_const_smul _), hψ.2.comp_smul (inv_ne_zero hs.ne')⟩
    rw [integral_map e.continuous.measurable.aemeasurable hψ.1.aestronglyMeasurable, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have l1 : Tendsto (fun R : ℝ => s ^ alphaExp ε * ∫ z, ψ z ∂latticeCov ε (s * R) w) atTop (𝓝 (s ^ alphaExp ε * ∫ z, ψ z ∂ρ)) :=
      ((h ψ hψ).comp (tendsto_id.const_mul_atTop hs)).const_mul _
    refine tendsto_nhds_unique (h _ hψe) (l1.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with R hR
    change _ = ∫ z, ψ (s⁻¹ • z) ∂latticeCov ε R w
    rw [integral_latticeCov ε (mul_pos hs hR) hw hψ, integral_latticeCov ε hR hw hψe, ← mul_assoc, Real.mul_rpow hs.le hR.le, ← mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero,
      one_mul]
    congr 1
    refine tsum_congr fun x => ?_
    congr 2
    rw [scaledSite, scaledSite, smul_smul, mul_inv]
  have h3 := congrArg (fun μ : Measure Space => μ B) key
  simp only [Measure.smul_apply, smul_eq_mul] at h3
  rw [← h3, Measure.map_apply e.continuous.measurable hB]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [e, smul_smul, inv_mul_cancel₀ hs.ne'] using hy
  · intro hz
    exact ⟨s⁻¹ • z, hz, by simp [smul_smul, mul_inv_cancel₀ hs.ne']⟩

/-- The density of the limit (line 3893). -/
theorem exists_density [IsFiniteMeasureOnCompacts ρ] (hε : 0 ≤ ε) (hw : ∀ x, 0 ≤ w x) (h : ConvergesCc (fun R => latticeCov ε R w) ρ) (hO : ∀ O : Space ≃ₗᵢ[ℝ] Space, ρ.map O = ρ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ψ : Space → ℝ, ∫ z, ψ z ∂ρ = c * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * ψ z := by
  obtain ⟨c, hc, e⟩ := homogeneousMeasure ρ (alphaExp ε) (by unfold alphaExp; linarith) (fun r => (isCompact_closedBall (0 : Space) r).measure_lt_top) hO
    fun s B hs hB => homogeneous hw h hs hB
  refine ⟨c, hc, fun ψ => ?_⟩
  have hm : Measurable fun x : Space => ENNReal.ofReal (c * ‖x‖ ^ (alphaExp ε - 3)) := ((measurable_norm.pow_const _).const_mul c).ennreal_ofReal
  rw [e, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun x => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]

/-! ### Balls -/

/-- `∫_{|v| ≤ 1} |v|^{a-3} dv`. -/
@[expose] noncomputable def ballMass (a : ℝ) : ℝ := ∫ v : Space, ‖v‖ ^ (a - 3) * (Metric.closedBall (0 : Space) 1).indicator (fun _ => 1) v

private theorem ball_scale (a : ℝ) {r : ℝ} (hr : 0 < r) : ∫ v : Space, ‖v‖ ^ (a - 3) * (Metric.closedBall (0 : Space) r).indicator (fun _ => 1) v = r ^ a * ballMass a := by
  have h := Measure.integral_comp_smul (volume : Measure Space) (fun v => ‖v‖ ^ (a - 3) * (Metric.closedBall (0 : Space) r).indicator (fun _ => (1 : ℝ)) v) r
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul] at h
  have h2 : ∫ v : Space, ‖r • v‖ ^ (a - 3) * (Metric.closedBall (0 : Space) r).indicator (fun _ => (1 : ℝ)) (r • v) = r ^ (a - 3) * ballMass a := by
    rw [ballMass, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hi : r • v ∈ Metric.closedBall (0 : Space) r ↔ v ∈ Metric.closedBall (0 : Space) 1 := by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_iff_le_one_right hr
    have hi' : (Metric.closedBall (0 : Space) r).indicator (fun _ => (1 : ℝ)) (r • v) = (Metric.closedBall (0 : Space) 1).indicator (fun _ => 1) v := by
      by_cases h1 : v ∈ Metric.closedBall (0 : Space) 1
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hi.2 h1)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h2 => h1 (hi.1 h2)]
    simp only [hi']
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _), mul_assoc]
  rw [h2, inv_mul_eq_div, eq_div_iff (by positivity)] at h
  rw [← h, mul_right_comm, ← Real.rpow_natCast r 3, ← Real.rpow_add hr]
  congr 2
  push_cast
  ring

theorem ballMass_pos {a : ℝ} (h0 : 0 < a) (h3 : a < 3) : 0 < ballMass a := by
  have h1 : 0 < volume.real (Metric.closedBall (0 : Space) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' (isCompact_closedBall (0 : Space) 1).measure_lt_top.ne
  refine h1.trans_le ?_
  have e : volume.real (Metric.closedBall (0 : Space) 1) = ∫ v : Space, (Metric.closedBall (0 : Space) 1).indicator (fun _ => (1 : ℝ)) v := by
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet]
    simp
  rw [e, ballMass]
  refine integral_mono_ae ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const (isCompact_closedBall (0 : Space) 1).measure_lt_top.ne))
    ((isWeightFn_ball zero_le_one).integrable h0) ?_
  have hne : ∀ᵐ v : Space, v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : Space))
  filter_upwards [hne] with v hv
  by_cases h : v ∈ Metric.closedBall (0 : Space) 1
  · rw [Set.indicator_of_mem h, mul_one]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.2 hv) (by simpa using h) (by linarith)
  · simp [h]

/-- A continuous function on the line that is one up to `r` and zero from `r'` on. -/
theorem exists_profile {r r' : ℝ} (hrr : r < r') : ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s, 0 ≤ φ s) ∧ (∀ s, φ s ≤ 1) ∧ (∀ s, s ≤ r → φ s = 1) ∧ ∀ s, r' ≤ s → φ s = 0 := by
  have h0 : 0 < r' - r := sub_pos.2 hrr
  refine ⟨fun s => max 0 (min 1 ((r' - s) / (r' - r))), by fun_prop, fun s => le_max_left _ _, fun s => max_le zero_le_one (min_le_left _ _), fun s hs => ?_, fun s hs => ?_⟩
  · have h1 : 1 ≤ (r' - s) / (r' - r) := (one_le_div h0).2 (by linarith)
    simp only
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · have h1 : (r' - s) / (r' - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
    exact max_eq_left ((min_le_right _ _).trans h1)

theorem isCc_radial {φ : ℝ → ℝ} (hφ : Continuous φ) {A : ℝ} (hA : ∀ s, A ≤ s → φ s = 0) : IsCc fun z : Space => φ ‖z‖ :=
  isCc_of_radius (hφ.comp continuous_norm) fun _ hz => hA _ hz.le

/-- The correlation of a radial function with itself is radial. -/
theorem exists_corr_radial {φ : ℝ → ℝ} (hφ : IsCc fun z : Space => φ ‖z‖) : ∃ χ : ℝ → ℝ, Continuous χ ∧ ∀ z : Space, corr (fun z => φ ‖z‖) (fun z => φ ‖z‖) z = χ ‖z‖ := by
  let e : Space := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨fun s => corr (fun z => φ ‖z‖) (fun z => φ ‖z‖) (s • e), (isCc_corr hφ hφ).1.comp (continuous_id.smul continuous_const), fun z => ?_⟩
  have hn : ‖z‖ = ‖‖z‖ • e‖ := by rw [norm_smul, he, mul_one, norm_norm]
  let O : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (z - ‖z‖ • e))ᗮ.reflection
  have hO : O z = ‖z‖ • e := Submodule.reflection_sub hn
  simp only
  rw [← hO, corr, corr]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun a => ?_)) (O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding fun a => φ ‖a‖ * φ ‖a + O z‖)
  simp only
  rw [← map_add, O.norm_map, O.norm_map]

/-- The density of the limit for radial functions. It uses only `ρ(sB) = s^α ρ(B)` for balls. -/
theorem exists_radial_density [IsFiniteMeasureOnCompacts ρ] (hε : 0 ≤ ε) (hε1 : ε < 1) (hw : ∀ x, 0 ≤ w x) (h : ConvergesCc (fun R => latticeCov ε R w) ρ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ φ : ℝ → ℝ, Continuous φ → ∫ z, φ ‖z‖ ∂ρ = c * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * φ ‖z‖ := by
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  have hV := ballMass_pos hα (by unfold alphaExp; linarith)
  have hfin (r : ℝ) : ρ (Metric.closedBall 0 r) ≠ ⊤ := (isCompact_closedBall (0 : Space) r).measure_lt_top.ne
  set c := (ρ (Metric.closedBall 0 1)).toReal / ballMass (alphaExp ε)
  have hc : 0 ≤ c := by positivity
  have hm : Measurable fun x : Space => ENNReal.ofReal (c * ‖x‖ ^ (alphaExp ε - 3)) := ((measurable_norm.pow_const _).const_mul c).ennreal_ofReal
  set τ : Measure Space := volume.withDensity fun x : Space => ENNReal.ofReal (c * ‖x‖ ^ (alphaExp ε - 3))
  -- the two measures of the closed balls agree
  have hball (r : ℝ) : ρ (Metric.closedBall 0 r) = τ (Metric.closedBall 0 r) := by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [Metric.closedBall_eq_empty.2 hr, measure_empty, measure_empty]
    · rw [Metric.closedBall_zero]
      have h1 : τ {0} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton _)
      have h2 := congrArg ENNReal.toReal (homogeneous hw h two_pos (measurableSet_singleton (0 : Space)))
      rw [Set.image_singleton, smul_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
      have h3 : 1 < (2 : ℝ) ^ alphaExp ε := Real.one_lt_rpow one_lt_two hα
      have h4 : (ρ {0}).toReal = 0 := by
        by_contra hne
        exact h3.ne' (mul_right_cancel₀ hne (by rw [← h2, one_mul]))
      rw [h1]
      exact ((ENNReal.toReal_eq_zero_iff _).1 h4).resolve_right (by simpa using hfin 0)
    · have h1 := homogeneous hw h hr (Metric.isClosed_closedBall (x := (0 : Space)) (ε := 1)).measurableSet
      rw [Set.image_smul, smul_unitClosedBall_of_nonneg hr.le] at h1
      have hi : Integrable fun z : Space => c * (‖z‖ ^ (alphaExp ε - 3) * (Metric.closedBall (0 : Space) r).indicator (fun _ => 1) z) :=
        ((isWeightFn_ball hr.le).integrable hα).const_mul c
      have h2 : τ (Metric.closedBall 0 r) = ENNReal.ofReal (c * (r ^ alphaExp ε * ballMass (alphaExp ε))) := by
        rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet, ← ball_scale _ hr, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => mul_nonneg hc (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))),
          ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ Metric.closedBall (0 : Space) r <;> simp [hz]
      rw [h1, h2, mul_left_comm, div_mul_cancel₀ _ hV.ne', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hfin 1)]
  -- so the images under the norm agree
  have hpre (a b : ℝ) : (fun z : Space => ‖z‖) ⁻¹' Set.Ioc a b = Metric.closedBall 0 b \ Metric.closedBall 0 a := by
    ext z
    simp [and_comm]
  have hmap : ρ.map (fun z : Space => ‖z‖) = τ.map fun z : Space => ‖z‖ := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) fun a b hab => ?_
    · rw [Measure.map_apply measurable_norm measurableSet_Ioc, hpre]
      exact measure_ne_top_of_subset Set.sdiff_subset (hfin b)
    · have hs : Metric.closedBall (0 : Space) a ⊆ Metric.closedBall 0 b := Metric.closedBall_subset_closedBall hab.le
      have hn := (Metric.isClosed_closedBall (x := (0 : Space)) (ε := a)).measurableSet.nullMeasurableSet (μ := ρ)
      have hn' := (Metric.isClosed_closedBall (x := (0 : Space)) (ε := a)).measurableSet.nullMeasurableSet (μ := τ)
      rw [Measure.map_apply measurable_norm measurableSet_Ioc, Measure.map_apply measurable_norm measurableSet_Ioc, hpre, measure_sdiff hs hn (hfin a),
        measure_sdiff hs hn' (hball a ▸ hfin a), hball a, hball b]
  refine ⟨c, hc, fun φ hφ => ?_⟩
  rw [← integral_map (φ := fun z : Space => ‖z‖) measurable_norm.aemeasurable hφ.aestronglyMeasurable, hmap, integral_map measurable_norm.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun x => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]

/-- The sums over the balls `|x| ≤ R`. The sphere has no mass, so the indicator function of the ball lies between functions in `C_c(ℝ³)`. -/
theorem tendsto_ball (hε : 0 ≤ ε) (hw : ∀ x, 0 ≤ w x) (h : ConvergesCc (fun R => latticeCov ε R w) ρ) {c : ℝ} (hc : 0 ≤ c)
    (hρ : ∀ φ : ℝ → ℝ, Continuous φ → ∫ z, φ ‖z‖ ∂ρ = c * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * φ ‖z‖) :
    Tendsto (fun R : ℝ => R ^ (-alphaExp ε) * ∑ x ∈ siteBall R, w x) atTop (𝓝 (c * ballMass (alphaExp ε))) := by
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  set V := ballMass (alphaExp ε)
  have hs (z : Space) : 0 ≤ ‖z‖ ^ (alphaExp ε - 3) := by positivity
  -- monotonicity in the test function
  have hmono {F G : Space → ℝ} {A : ℝ} (hF : ∀ z : Space, A < ‖z‖ → F z = 0) (hG : ∀ z : Space, A < ‖z‖ → G z = 0) (hFG : ∀ z, F z ≤ G z) {R : ℝ} (hR : 0 < R) :
      R ^ (-alphaExp ε) * ∑' x, w x * F (scaledSite R x) ≤ R ^ (-alphaExp ε) * ∑' x, w x * G (scaledSite R x) :=
    mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hFG _) (hw x)) (summable_of_hasFiniteSupport (finite_support hR hF w))
      (summable_of_hasFiniteSupport (finite_support hR hG w))) (Real.rpow_nonneg hR.le _)
  have hpow : Tendsto (fun r : ℝ => c * (r ^ alphaExp ε * V)) (𝓝 1) (𝓝 (c * V)) := by
    have h1 : ContinuousAt (fun r : ℝ => c * (r ^ alphaExp ε * V)) 1 := by
      exact continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).mul continuousAt_const)
    simpa [ContinuousAt] using h1
  have zero_ind {r : ℝ} {z : Space} (hz : r < ‖z‖) : (Metric.closedBall (0 : Space) r).indicator (fun _ => (1 : ℝ)) z = 0 := Set.indicator_of_notMem (by simpa using hz) _
  -- the bump function between the balls of the radii `r < r'`
  have bump {r r' : ℝ} (hrr : r < r') : ∃ φ : ℝ → ℝ, Continuous φ ∧ IsCc (fun z : Space => φ ‖z‖) ∧ (∀ z : Space, r' < ‖z‖ → φ ‖z‖ = 0) ∧
      (∀ z : Space, (Metric.closedBall (0 : Space) r).indicator (fun _ => 1) z ≤ φ ‖z‖) ∧ ∀ z : Space, φ ‖z‖ ≤ (Metric.closedBall (0 : Space) r').indicator (fun _ => 1) z := by
    obtain ⟨φ, k0, k1, k2, k3, k4⟩ := exists_profile hrr
    refine ⟨φ, k0, isCc_radial k0 k4, fun z hz => k4 _ hz.le, fun z => ?_, fun z => ?_⟩
    · by_cases h1 : z ∈ Metric.closedBall (0 : Space) r
      · rw [Set.indicator_of_mem h1, k3 _ (by simpa using h1)]
      · rw [Set.indicator_of_notMem h1]
        exact k1 _
    · by_cases h1 : z ∈ Metric.closedBall (0 : Space) r'
      · rw [Set.indicator_of_mem h1]
        exact k2 _
      · rw [Set.indicator_of_notMem h1, k4 _ (le_of_not_ge fun h2 => h1 (by simpa using h2))]
  have hval {r : ℝ} (hr : 0 < r) : c * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * (Metric.closedBall (0 : Space) r).indicator (fun _ => 1) z = c * (r ^ alphaExp ε * V) := by rw [ball_scale _ hr]
  have hint {ψ : Space → ℝ} (hψ : IsCc ψ) : Integrable fun z : Space => ‖z‖ ^ (alphaExp ε - 3) * ψ z := by
    obtain ⟨M, A, hF⟩ := isWeightFn_of_isCc hψ
    exact hF.integrable hα
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨θ, hθ, hball⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hpow (η / 2) (by positivity))
  set t := min (θ / 2) (1 / 2)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have ht2 : t < θ := (min_le_left _ _).trans_lt (by linarith)
  have u1 := hball (y := 1 + t) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]; exact ht2)
  have u2 := hball (y := 1 - t) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact ht2)
  rw [Real.dist_eq] at u1 u2
  obtain ⟨p, hpc, hp, p0, p1, p2⟩ := bump (r := 1) (r' := 1 + t) (by linarith)
  obtain ⟨m, hmc, hm, m0, m1, m2⟩ := bump (r := 1 - t) (r' := 1) (by linarith)
  have v1 : ∫ z, p ‖z‖ ∂ρ ≤ c * ((1 + t) ^ alphaExp ε * V) := by
    rw [hρ p hpc, ← hval (by linarith)]
    exact mul_le_mul_of_nonneg_left (integral_mono (hint hp) ((isWeightFn_ball (by linarith)).integrable hα) fun z => mul_le_mul_of_nonneg_left (p2 z) (hs z)) hc
  have v2 : c * ((1 - t) ^ alphaExp ε * V) ≤ ∫ z, m ‖z‖ ∂ρ := by
    rw [hρ m hmc, ← hval (by linarith)]
    exact mul_le_mul_of_nonneg_left (integral_mono ((isWeightFn_ball (by linarith)).integrable hα) (hint hm) fun z => mul_le_mul_of_nonneg_left (m1 z) (hs z)) hc
  filter_upwards [Metric.tendsto_nhds.1 (h _ hp) (η / 2) (by positivity), Metric.tendsto_nhds.1 (h _ hm) (η / 2) (by positivity), eventually_gt_atTop 0] with R k1 k2 hR
  rw [Real.dist_eq, integral_latticeCov ε hR hw hp] at k1
  rw [Real.dist_eq, integral_latticeCov ε hR hw hm] at k2
  have n1 := hmono (A := 1 + t) (fun z hz => zero_ind (by linarith)) p0 p1 hR
  have n2 := hmono m0 (fun z hz => zero_ind hz) m2 hR
  rw [← sum_siteBall hR] at n1 n2
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at u1 u2 k1 k2
  constructor <;> linarith [u1.1, u1.2, u2.1, u2.2, k1.1, k1.2, k2.1, k2.2]

end Phi44Eps.Proofs.LimitCov
