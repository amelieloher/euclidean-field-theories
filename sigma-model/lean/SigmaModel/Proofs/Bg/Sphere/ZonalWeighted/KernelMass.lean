module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Uniform normalization and cap mass for the zonal kernels (L3280–L3282)

The rotation-invariance argument adapts `SigmaModel/Proofs/Bg/Sphere/Group/Uniform.lean`,
which ports balaban-lean, `Balaban/Model/SphereMeasure.lean`, under Apache-2.0 (`LICENSE`).
-/

public section

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

variable {n : ℕ}

@[expose] def normalizer (ε : ℝ) (e : Sph n) : ℝ := ∫ v, zonalProfile ε e v ∂sphUnif n

theorem normalizer_pos {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (e : Sph n) :
    0 < normalizer ε e := integral_profile_pos e hε hε'

private theorem uniform_rot (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (rotSpin g) (sphUnif n) (sphUnif n) := by
  have hc : Continuous (rotSpin g) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk _
  have hvol : MeasurePreserving g.toHomeomorph.toMeasurableEquiv
      (volume : Measure (Amb n)) volume := g.measurePreserving
  have hsphere : Measure.map (rotSpin g) (volume : Measure (Amb n)).toSphere = volume.toSphere := by
    ext s hs : 1
    rw [Measure.map_apply hc.measurable hs, Measure.toSphere_apply' _ (hs.preimage hc.measurable),
      Measure.toSphere_apply' _ hs]
    congr 1
    have heq : Ioo (0 : ℝ) 1 • (Subtype.val '' (rotSpin g ⁻¹' s) : Set (Amb n)) =
        g ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s : Set (Amb n))) := by
      ext z
      constructor
      · rintro ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨a, ha, g v.1, ⟨rotSpin g v, hv, rfl⟩, by simp⟩
      · rintro ⟨a, ha, _, ⟨v, hv, rfl⟩, hz⟩
        refine ⟨a, ha, g.symm v.1, ⟨rotSpin g.symm v, ?_, rfl⟩, ?_⟩
        · simpa [rotSpin] using hv
        · apply g.injective
          simpa using hz
    rw [heq]
    exact hvol.measure_preimage_equiv _
  exact ⟨hc.measurable, by
    rw [sphUnif, SigmaModel.normalize, Measure.map_smul _ hc.measurable.aemeasurable, hsphere]⟩

private theorem profile_rot (g : Amb n ≃ₗᵢ[ℝ] Amb n) (ε : ℝ) (e v : Sph n) :
    zonalProfile ε (rotSpin g e) (rotSpin g v) = zonalProfile ε e v := by
  unfold zonalProfile
  rw [norm_sq_proj, norm_sq_proj]
  simp only [height, rotSpin, g.inner_map_map, g.norm_map]

theorem normalizer_eq (ε : ℝ) (e v : Sph n) : normalizer ε e = normalizer ε v := by
  let g := (ℝ ∙ ((e : Amb n) - (v : Amb n)))ᗮ.reflection
  have hv : rotSpin g e = v := Subtype.ext (Submodule.reflection_sub (by simp))
  calc
    _ = ∫ u, zonalProfile ε (rotSpin g e) (rotSpin g u) ∂sphUnif n := by
      exact integral_congr_ae (.of_forall fun u => (profile_rot g ε e u).symm)
    _ = _ := by
      rw [hv, ← integral_map (uniform_rot g).measurable.aemeasurable
        (continuous_profile v ε).aestronglyMeasurable, (uniform_rot g).map_eq]
      rfl

theorem normalizer_scale (e : Sph n) {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (ht : 0 < t) (ht' : t ≤ 1) :
    normalizer (ε * t) e = t ^ (n - 1) * normalizer ε e := by
  have hεt : ε * t ≤ 1 / 2 := (mul_le_of_le_one_right hε.le ht').trans hε'
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have hint (δ : ℝ) : Integrable (zonalProfile δ e) (sphUnif n) :=
    (continuous_profile e δ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := lintegral_profile_dilate e hε hε' ht ht' (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall
    (profile_nonneg e (mul_pos hε ht) hεt)),
    ← ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall (profile_nonneg e hε hε')),
    ← ENNReal.ofReal_mul (pow_nonneg ht.le _)] at h
  apply_fun ENNReal.toReal at h
  change (ENNReal.ofReal (normalizer (ε * t) e)).toReal =
    (ENNReal.ofReal (t ^ (n - 1) * normalizer ε e)).toReal at h
  rw [ENNReal.toReal_ofReal (normalizer_pos (mul_pos hε ht) hεt e).le,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg ht.le _) (normalizer_pos hε hε' e).le)] at h
  exact h

theorem integral_zonalDensity (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∫ v, zonalDensity ε e v ∂sphUnif n = 1 := by
  rw [show zonalDensity ε e = fun v => zonalProfile ε e v / normalizer ε e from rfl,
    integral_div]
  exact div_self (normalizer_pos hε hε' e).ne'

theorem zonalDensity_symm (ε : ℝ) (e v : Sph n) :
    zonalDensity ε e v = zonalDensity ε v e := by
  change zonalProfile ε e v / normalizer ε e = zonalProfile ε v e / normalizer ε v
  rw [normalizer_eq ε e v]
  unfold zonalProfile
  rw [norm_sq_proj, norm_sq_proj]
  simp only [norm_eq_of_mem_sphere, height, real_inner_comm (v : Amb n) (e : Amb n)]

private theorem profile_large_on_small_cap (e : Sph n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) {v : Sph n} (hv : v ∈ closedBall e (2 * ε)) :
    (1 / 2) * expNegInvGlue (3 / 4) ≤ zonalProfile (4 * ε) e v := by
  have hd : dist e v ≤ 2 * ε := by simpa [dist_comm v e] using mem_closedBall.mp hv
  have hsq := dist_sq_sph e v
  have hdsq : dist e v ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ dist_nonneg hd _
  have hh : 1 / 2 ≤ height e v := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')]
  have hp := norm_sq_proj e (v : Amb n)
  rw [norm_eq_of_mem_sphere, one_pow] at hp
  have hproj : ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 ≤ (2 * ε) ^ 2 := by
    nlinarith [sq_nonneg (1 - height e v)]
  have hcap : v ∈ graphCap e (4 * ε) := by
    refine ⟨by linarith, ?_⟩
    nlinarith [norm_nonneg (spinProj (e : Amb n) (v : Amb n)), sq_pos_of_pos hε]
  rw [zonalProfile_on_cap e (by linarith) hcap]
  refine mul_le_mul hh (expNegInvGlue.monotone ?_) (expNegInvGlue.nonneg _) (by linarith)
  have hrat : ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 / (4 * ε) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < 4 * ε))]
    nlinarith
  linarith

theorem cap_mass_bound (n : ℕ) (hn : 0 < n) :
    ∃ R : ℝ, 0 < R ∧ ∀ e : Sph n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (sphUnif n).real (closedBall e (2 * ε)) ≤ R * normalizer ε e := by
  classical
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let e₀ : Sph n := ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1, by
    simp⟩
  let b := (1 / 2) * expNegInvGlue (3 / 4)
  have hb : 0 < b := mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num))
  let R₁ := (4 : ℝ) ^ (n - 1) / b
  let R₂ := (4 : ℝ) ^ (n - 1) / normalizer (1 / 2) e₀
  have hR₁ : 0 < R₁ := div_pos (by positivity) hb
  have hR₂ : 0 < R₂ := div_pos (by positivity) (normalizer_pos (by norm_num) (by rfl) e₀)
  refine ⟨R₁ + R₂, add_pos hR₁ hR₂, fun e ε hε hε' => ?_⟩
  have hN := normalizer_pos hε hε' e
  by_cases hsmall : ε ≤ 1 / 8
  · have hsc := normalizer_scale e (ε := 4 * ε) (t := 1 / 4) (by positivity)
      (by linarith) (by norm_num) (by norm_num)
    rw [show 4 * ε * (1 / 4) = ε by ring] at hsc
    have hi : (sphUnif n).real (closedBall e (2 * ε)) * b ≤ normalizer (4 * ε) e := by
      rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator measurableSet_closedBall]
      exact integral_mono ((integrable_const b).indicator measurableSet_closedBall)
        ((continuous_profile e _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun v => by
          by_cases hv : v ∈ closedBall e (2 * ε)
          · rw [indicator_of_mem hv]
            exact profile_large_on_small_cap e hε hsmall hv
          · rw [indicator_of_notMem hv]
            exact profile_nonneg e (by positivity) (by linarith) v)
    have hq : normalizer (4 * ε) e = (4 : ℝ) ^ (n - 1) * normalizer ε e := by
      rw [hsc, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hi' : (sphUnif n).real (closedBall e (2 * ε)) ≤ R₁ * normalizer ε e := by
      change _ ≤ ((4 : ℝ) ^ (n - 1) / b) * normalizer ε e
      rw [div_mul_eq_mul_div, ← hq, le_div_iff₀ hb]
      exact hi
    exact hi'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR₂.le) hN.le)
  · have hsc := normalizer_scale e (ε := 1 / 2) (t := 2 * ε) (by norm_num) le_rfl
      (by positivity) (by linarith)
    rw [show (1 / 2) * (2 * ε) = ε by ring, normalizer_eq (1 / 2) e e₀] at hsc
    have hc : (1 / 4 : ℝ) ^ (n - 1) ≤ (2 * ε) ^ (n - 1) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [lt_of_not_ge hsmall]) _
    have hone : 1 ≤ R₂ * normalizer ε e := by
      rw [hsc]
      calc
        1 = R₂ * ((1 / 4 : ℝ) ^ (n - 1) * normalizer (1 / 2) e₀) := by
          dsimp [R₂]
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
          field_simp [(normalizer_pos (by norm_num) le_rfl e₀).ne']
          exact (div_self (normalizer_pos (by norm_num) le_rfl e₀).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
          (normalizer_pos (by norm_num) le_rfl e₀).le) hR₂.le
    exact (measureReal_le_one.trans hone).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR₁.le) hN.le)

end

end SigmaModel.Bg.ZonalWeighted
