module

public import SigmaModel.Proofs.Bg.Sphere.Zonal.Density
public import SigmaModel.Proofs.Bg.Gauss.Sphere.GraphArea

/-! # Comparison of the support mass and the zonal normalizer for L3280. -/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace SigmaModel.Bg.Zonal

noncomputable section

private def chartHeight {n : ℕ} {e : Sph n} (z : SpinTangent e) : ℝ :=
  Real.sqrt (1 - ‖z‖ ^ 2)

private theorem chartHeight_sq {n : ℕ} {e : Sph n} (z : SpinTangent e) (hz : ‖z‖ ≤ 1) :
    chartHeight z ^ 2 = 1 - ‖z‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg z])

private theorem chart_dist_sq {n : ℕ} (e : Sph n) (z : SpinTangent e) (hz : ‖z‖ ≤ 1) :
    dist (spinGraphChart e z) (e : Amb n) ^ 2 = 2 - 2 * chartHeight z := by
  have hz' : inner ℝ (e : Amb n) (z : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hs : chartHeight z • (e : Amb n) - (e : Amb n) = (chartHeight z - 1) • (e : Amb n) := by
    simp [sub_smul]
  rw [dist_eq_norm, spinGraphChart, add_comm, add_sub_assoc]
  change ‖(z : Amb n) + (chartHeight z • (e : Amb n) - (e : Amb n))‖ ^ 2 = _
  rw [hs, norm_add_sq_real,
    real_inner_smul_right, show inner ℝ (z : Amb n) (e : Amb n) = 0 by
      rw [real_inner_comm, hz'], norm_smul, he]
  change ‖z‖ ^ 2 + 2 * ((chartHeight z - 1) * 0) +
    (‖chartHeight z - 1‖ * 1) ^ 2 = _
  rw [Real.norm_eq_abs, mul_one, sq_abs]
  nlinarith [chartHeight_sq z hz]

private def hemisphere {n : ℕ} (e : Sph n) : Set (Sph n) :=
  {q | 0 < inner ℝ (e : Amb n) (q : Amb n)}

private def sphereChartMeasure {n : ℕ} (e : Sph n) : Measure (SpinTangent e) :=
  ((volume : Measure (SpinTangent e)).restrict (ball 0 1)).withDensity
    (fun z => ((volume : Measure (Amb n)).toSphere univ)⁻¹ *
      ENNReal.ofReal (chartHeight z)⁻¹)

private theorem cap_measure {n : ℕ} (e : Sph n) (s : Set (Amb n)) (hs : MeasurableSet s)
    (hsub : Subtype.val ⁻¹' s ⊆ hemisphere e) :
    sphUnif n (Subtype.val ⁻¹' s) = sphereChartMeasure e (spinGraphChart e ⁻¹' s) := by
  have h := congrArg (fun μ : Measure (Amb n) => μ s) (SphereGraphArea.map_restrict_graph e)
  change ((sphUnif n).restrict (hemisphere e)).map Subtype.val s =
    (sphereChartMeasure e).map (spinGraphChart e) s at h
  rwa [Measure.map_apply measurable_subtype_coe hs,
    Measure.map_apply (SphereGraphArea.continuous_spinGraphChart e).measurable hs,
    Measure.restrict_apply (hs.preimage measurable_subtype_coe), inter_eq_left.mpr hsub] at h

private theorem chart_measure_apply {n : ℕ} (e : Sph n) {s : Set (SpinTangent e)}
    (hs : MeasurableSet s) :
    sphereChartMeasure e s =
      ∫⁻ z in s ∩ ball 0 1, ((volume : Measure (Amb n)).toSphere univ)⁻¹ *
        ENNReal.ofReal (chartHeight z)⁻¹ := by
  rw [sphereChartMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]

private theorem cap_upper {n : ℕ} (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    sphUnif n (closedBall e (2 * ε)) ≤
      (((volume : Measure (Amb n)).toSphere univ)⁻¹ * 2) *
        volume (ball (0 : SpinTangent e) (3 * ε)) := by
  change sphUnif n (Subtype.val ⁻¹' closedBall (e : Amb n) (2 * ε)) ≤ _
  rw [cap_measure e _ measurableSet_closedBall]
  · let s := spinGraphChart e ⁻¹' closedBall (e : Amb n) (2 * ε)
    have hs : MeasurableSet s :=
      measurableSet_closedBall.preimage (SphereGraphArea.continuous_spinGraphChart e).measurable
    rw [chart_measure_apply e hs]
    have hb (z : SpinTangent e) (hz : z ∈ s ∩ ball 0 1) :
        1 / 2 ≤ chartHeight z ∧ ‖z‖ < 3 * ε := by
      have hr : ‖z‖ < 1 := by simpa using hz.2
      have hd : dist (spinGraphChart e z) (e : Amb n) ≤ 2 * ε := hz.1
      have hd' := pow_le_pow_left₀ dist_nonneg hd 2
      rw [chart_dist_sq e z hr.le] at hd'
      have h₁ : 1 / 2 ≤ chartHeight z := by
        nlinarith [sq_nonneg (chartHeight z), mul_nonneg hε.le (sub_nonneg.mpr hε')]
      have h₂ : chartHeight z ≤ 1 := by
        nlinarith [chartHeight_sq z hr.le, Real.sqrt_nonneg (1 - ‖z‖ ^ 2)]
      have h₃ : ‖z‖ ^ 2 ≤ (2 * ε) ^ 2 := by
        nlinarith [chartHeight_sq z hr.le, sq_nonneg (1 - chartHeight z)]
      exact ⟨h₁, by
        by_contra! h
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ‖z‖ + 3 * ε by positivity),
          sq_pos_of_pos hε]⟩
    calc
      _ ≤ ∫⁻ _ in s ∩ ball 0 1, ((volume : Measure (Amb n)).toSphere univ)⁻¹ * 2 := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hs.inter measurableSet_ball)] with z hz
        gcongr
        have hh := (hb z hz).1
        have hp : 0 < chartHeight z := by linarith
        have hi := ENNReal.ofReal_le_ofReal ((inv_le_inv₀ hp
          (by norm_num : (0 : ℝ) < 1 / 2)).2 hh)
        convert hi using 1
        norm_num
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        gcongr
        exact fun z hz => by simpa using (hb z hz).2
  · intro q hq
    have hd : dist q e ≤ 2 * ε := hq
    have hd' := pow_le_pow_left₀ dist_nonneg hd 2
    rw [dist_comm q e, chord_sq] at hd'
    change 0 < inner ℝ (e : Amb n) (q : Amb n)
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')]

private theorem cap_lower {n : ℕ} (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ((volume : Measure (Amb n)).toSphere univ)⁻¹ *
      volume (ball (0 : SpinTangent e) (ε / 4)) ≤ sphUnif n (ball e (ε / 2)) := by
  change _ ≤ sphUnif n (Subtype.val ⁻¹' ball (e : Amb n) (ε / 2))
  rw [cap_measure e _ measurableSet_ball]
  · let s := spinGraphChart e ⁻¹' ball (e : Amb n) (ε / 2)
    have hs : MeasurableSet s :=
      measurableSet_ball.preimage (SphereGraphArea.continuous_spinGraphChart e).measurable
    rw [chart_measure_apply e hs]
    have hl : ((volume : Measure (Amb n)).toSphere univ)⁻¹ *
        volume (ball (0 : SpinTangent e) (ε / 4)) =
        ∫⁻ _ : SpinTangent e in ball 0 (ε / 4), ((volume : Measure (Amb n)).toSphere univ)⁻¹ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    rw [hl]
    have hsub : ball (0 : SpinTangent e) (ε / 4) ⊆ s ∩ ball 0 1 := by
      intro z hz
      have hr : ‖z‖ < ε / 4 := by simpa using hz
      have hr' : ‖z‖ < 1 := by linarith
      refine ⟨?_, by simpa using hr'⟩
      have hc := chartHeight_sq z hr'.le
      have hp : 0 ≤ chartHeight z := Real.sqrt_nonneg _
      have hle : chartHeight z ≤ 1 := by nlinarith
      have hd : dist (spinGraphChart e z) (e : Amb n) ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
        rw [chart_dist_sq e z hr'.le]
        nlinarith [mul_nonneg hp (sub_nonneg.mpr hle)]
      show dist (spinGraphChart e z) (e : Amb n) < ε / 2
      by_contra! h
      nlinarith [pow_le_pow_left₀ (show 0 ≤ ε / 2 by positivity) h 2,
        pow_le_pow_left₀ (norm_nonneg z) hr.le 2, sq_pos_of_pos hε]
    refine le_trans ?_ (lintegral_mono_set hsub)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball :
      MeasurableSet (ball (0 : SpinTangent e) (ε / 4)))] with z hz
    nth_rw 1 [← mul_one ((volume : Measure (Amb n)).toSphere univ)⁻¹]
    gcongr
    have hr : ‖z‖ < 1 := by
      have : ‖z‖ < ε / 4 := by simpa using hz
      linarith
    have hh : chartHeight z ≤ 1 := by
      nlinarith [chartHeight_sq z hr.le, Real.sqrt_nonneg (1 - ‖z‖ ^ 2)]
    have hp : 0 < chartHeight z := Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
    have h := ENNReal.ofReal_le_ofReal ((one_le_inv₀ hp).2 hh)
    rwa [ENNReal.ofReal_one] at h
  · intro q hq
    have hd : dist q e < ε / 2 := hq
    have hd' := pow_le_pow_left₀ dist_nonneg hd.le 2
    rw [dist_comm q e, chord_sq] at hd'
    change 0 < inner ℝ (e : Amb n) (q : Amb n)
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')]

private theorem tangent_finrank {n : ℕ} (e : Sph n) :
    Module.finrank ℝ (SpinTangent e) = n - 1 := by
  have he : (e : Amb n) ≠ 0 := by
    intro he
    have h : ‖(e : Amb n)‖ = 1 := by simp
    simp [he] at h
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e : Amb n))
  rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at h
  change 1 + Module.finrank ℝ (SpinTangent e) = n at h
  omega

private theorem cap_ratio {n : ℕ} (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    (sphUnif n).real (closedBall e (2 * ε)) ≤
      (2 * 12 ^ (n - 1)) * (sphUnif n).real (ball e (ε / 2)) := by
  have hscale : (3 : ℝ) * ε = 12 * (ε / 4) := by ring
  have hvol := (volume : Measure (SpinTangent e)).addHaar_ball_mul_of_pos
    (0 : SpinTangent e) (r := 12) (by norm_num) (ε / 4)
  rw [← hscale, tangent_finrank e] at hvol
  have h : sphUnif n (closedBall e (2 * ε)) ≤
      ENNReal.ofReal (2 * 12 ^ (n - 1)) * sphUnif n (ball e (ε / 2)) :=
    (cap_upper e hε hε').trans (by
      rw [hvol]
      calc
        _ = ENNReal.ofReal (2 * 12 ^ (n - 1)) *
            (((volume : Measure (Amb n)).toSphere univ)⁻¹ *
              volume (ball (0 : SpinTangent e) (ε / 4))) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
        _ ≤ _ := by gcongr; exact cap_lower e hε hε')
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (2 * 12 ^ (n - 1) : ℝ))] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

private theorem profile_lower {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (e q : Sph n) (hq : q ∈ ball e (ε / 2)) :
    (3 / 4 : ℝ) * expNegInvGlue (3 / 4) ≤ zonalProfile ε e q := by
  have hdist : dist e q ≤ ε / 2 := (dist_comm q e ▸ (mem_ball.mp hq)).le
  have hd := pow_le_pow_left₀ dist_nonneg hdist 2
  rw [chord_sq] at hd
  let h := inner ℝ (e : Amb n) (q : Amb n)
  change 2 - 2 * h ≤ (ε / 2) ^ 2 at hd
  have h₀ : 3 / 4 ≤ h := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')]
  have hp : ‖spinProj (e : Amb n) (q : Amb n)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [norm_spinProj_sq, show ‖(q : Amb n)‖ = 1 by simp]
    change 1 ^ 2 - h ^ 2 ≤ _
    nlinarith [sq_nonneg (1 - h)]
  have ha : 3 / 4 ≤ 1 - ‖spinProj (e : Amb n) (q : Amb n)‖ ^ 2 / ε ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hε)).mpr (show
      ‖spinProj (e : Amb n) (q : Amb n)‖ ^ 2 ≤ (1 / 4 : ℝ) * ε ^ 2 by nlinarith)
    linarith
  unfold zonalProfile
  dsimp only
  rw [Real.smoothTransition.one_of_one_le (by change 1 ≤ 4 * h - 2; linarith), one_mul]
  exact mul_le_mul h₀ (expNegInvGlue.monotone ha) (expNegInvGlue.nonneg _) (by linarith)

theorem support_mass_le_normalizer (n : ℕ) (hn : 0 < n) :
    ∃ R : ℝ, 0 < R ∧ ∀ (e : Sph n) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      (sphUnif n).real (closedBall e (2 * ε)) ≤ R * ∫ v, zonalProfile ε e v ∂sphUnif n := by
  let a : ℝ := (3 / 4) * expNegInvGlue (3 / 4)
  have ha : 0 < a := mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num))
  refine ⟨(2 * 12 ^ (n - 1)) / a, by positivity, fun e ε hε hε' => ?_⟩
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have hnorm := normalizer_pos ε e
  have hnonneg (v : Sph n) : 0 ≤ zonalProfile ε e v := by
    have hd := (ZonalDensity.proof n hn ε hε hε' e).2.2.2 v |>.1
    change 0 ≤ zonalProfile ε e v / _ at hd
    simpa only [div_mul_cancel₀ _ hnorm.ne'] using mul_nonneg hd hnorm.le
  have hi := (continuous_profile ε e).integrable_of_hasCompactSupport
    (μ := sphUnif n) (HasCompactSupport.of_compactSpace _)
  have hlower : (sphUnif n).real (ball e (ε / 2)) * a ≤
      ∫ v, zonalProfile ε e v ∂sphUnif n := by
    calc
      _ = ∫ _ in ball e (ε / 2), a ∂sphUnif n := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ v in ball e (ε / 2), zonalProfile ε e v ∂sphUnif n := by
        refine setIntegral_mono_on (integrable_const a).integrableOn hi.integrableOn
          measurableSet_ball (profile_lower hε hε' e)
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self (ae_of_all _ hnonneg) hi
  exact (cap_ratio e hε hε').trans (by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlower (by positivity))

end

end SigmaModel.Bg.Zonal

