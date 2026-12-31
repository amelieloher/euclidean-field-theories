module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationJacobian
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transport of the zonal profile under graph dilations (L3275–L3285)

The height in the profile cancels the height ratio in the ambient Jacobian.
-/

public section

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

variable {n : ℕ}

def angular (e : Sph n) (x : Amb n) : Sph n :=
  if hx : x = 0 then e else
    ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

theorem angular_coe (e : Sph n) (x : Amb n) (hx : x ≠ 0) :
    (angular e x : Amb n) = ‖x‖⁻¹ • x := by simp [angular, hx]

theorem measurable_angular (e : Sph n) : Measurable (angular e) := by
  have hm : Measurable (fun x => (angular e x : Amb n)) := by
    rw [show (fun x => (angular e x : Amb n)) =
      fun x => if x = 0 then (e : Amb n) else ‖x‖⁻¹ • x by
        funext x
        by_cases hx : x = 0 <;> simp [angular, hx]]
    exact measurable_const.ite (measurableSet_singleton _) (by fun_prop)
  exact Measurable.subtype_mk hm

theorem angular_smul_spin (e v : Sph n) {r : ℝ} (hr : 0 < r) :
    angular e (r • (v : Amb n)) = v := by
  apply Subtype.ext
  have hv : ‖r • (v : Amb n)‖ = r := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [angular_coe _ _ (by rw [← norm_ne_zero_iff, hv]; exact hr.ne'), hv,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private def puncturedBall (n : ℕ) : Set (Amb n) := {x | 0 < ‖x‖ ∧ ‖x‖ < 1}

private theorem measurableSet_puncturedBall (n : ℕ) : MeasurableSet (puncturedBall n) :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

private theorem cone_eq (e : Sph n) (s : Set (Sph n)) :
    angular e ⁻¹' s ∩ puncturedBall n = Ioo (0 : ℝ) 1 • (Subtype.val '' s) := by
  ext x
  constructor
  · rintro ⟨hx, ⟨hpos, hlt⟩⟩
    refine ⟨‖x‖, ⟨hpos, hlt⟩, (angular e x : Amb n), ⟨angular e x, hx, rfl⟩, ?_⟩
    change ‖x‖ • (angular e x : Amb n) = x
    rw [angular_coe _ _ (norm_pos_iff.mp hpos), smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change angular e (r • (v : Amb n)) ∈ s
      rwa [angular_smul_spin e v hr.1]
    · change 0 < ‖r • (v : Amb n)‖ ∧ ‖r • (v : Amb n)‖ < 1
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1] using hr

private theorem sphere_eq_map (e : Sph n) :
    (volume : Measure (Amb n)).toSphere =
      (n : ℝ≥0∞) • ((volume.restrict (puncturedBall n)).map (angular e)) := by
  ext s hs : 1
  rw [Measure.toSphere_apply' _ hs, Measure.smul_apply, Measure.map_apply
    (measurable_angular e) hs, Measure.restrict_apply (hs.preimage (measurable_angular e)),
    cone_eq]
  simp

private theorem lintegral_sphere (e : Sph n) (f : Sph n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, f v ∂sphUnif n) =
      ((volume : Measure (Amb n)).toSphere univ)⁻¹ * (n : ℝ≥0∞) *
        ∫⁻ x in puncturedBall n, f (angular e x) := by
  rw [sphUnif, SigmaModel.normalize, lintegral_smul_measure]
  conv_lhs =>
    enter [2]
    rw [sphere_eq_map e, lintegral_smul_measure, lintegral_map hf (measurable_angular e)]
  simp [smul_eq_mul, mul_assoc]

@[expose] def graphCap (e : Sph n) (ε : ℝ) : Set (Sph n) :=
  {v | 0 < height e v ∧ ‖spinProj (e : Amb n) (v : Amb n)‖ < ε}

theorem measurableSet_graphCap (e : Sph n) (ε : ℝ) : MeasurableSet (graphCap e ε) :=
  (measurableSet_lt measurable_const ((continuous_height e).comp
    continuous_subtype_val).measurable).inter
      (measurableSet_lt ((continuous_proj e).comp continuous_subtype_val).norm.measurable
        measurable_const)

theorem height_of_graphCap (e : Sph n) {ε : ℝ} (hε : ε ≤ 1 / 2)
    {v : Sph n} (hv : v ∈ graphCap e ε) : 3 / 4 ≤ height e v := by
  have hv₁ : 0 < height e v := hv.1
  have hv₂ : ‖spinProj (e : Amb n) (v : Amb n)‖ < 1 / 2 := hv.2.trans_le hε
  have hp := norm_sq_proj e (v : Amb n)
  have hpos := norm_nonneg (spinProj (e : Amb n) (v : Amb n))
  rw [norm_eq_of_mem_sphere, one_pow] at hp
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hv₂) (show 0 < 1 / 2 +
    ‖spinProj (e : Amb n) (v : Amb n)‖ by linarith),
    mul_pos (sub_pos.mpr hbad) (show 0 < 3 / 4 + height e v by linarith)]

theorem zonalProfile_on_cap (e : Sph n) {ε : ℝ} (hε : ε ≤ 1 / 2) {v : Sph n}
    (hv : v ∈ graphCap e ε) :
    zonalProfile ε e v =
      height e v * expNegInvGlue (1 - ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 / ε ^ 2) := by
  change Real.smoothTransition (4 * height e v - 2) * height e v * _ = _
  rw [Real.smoothTransition.one_of_one_le (by linarith [height_of_graphCap e hε hv]), one_mul]

theorem zonalProfile_off_cap (e : Sph n) {ε : ℝ} (hε : 0 < ε) {v : Sph n}
    (hv : v ∉ graphCap e ε) : zonalProfile ε e v = 0 := by
  change Real.smoothTransition (4 * height e v - 2) * height e v * _ = _
  change ¬ (0 < height e v ∧ ‖spinProj (e : Amb n) (v : Amb n)‖ < ε) at hv
  by_cases hh : 0 < height e v
  · have hp := le_of_not_gt (fun hp => hv ⟨hh, hp⟩)
    have hs : ε ^ 2 ≤ ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 := by
      gcongr
    rw [expNegInvGlue.zero_of_nonpos, mul_zero]
    exact sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hε)).2 (by simpa using hs))
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith [le_of_not_gt hh]), zero_mul, zero_mul]

private def coneCap (e : Sph n) (ε : ℝ) : Set (Amb n) :=
  {x | 0 < height e x ∧ ‖x‖ < 1 ∧ ‖spinProj (e : Amb n) x‖ < ε * ‖x‖}

private theorem coneCap_eq (e : Sph n) (ε : ℝ) :
    coneCap e ε = angular e ⁻¹' graphCap e ε ∩ puncturedBall n := by
  ext x
  by_cases hx : x = 0
  · simp [hx, coneCap, puncturedBall, height]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [mem_inter_iff, mem_preimage]
  change (0 < height e x ∧ ‖x‖ < 1 ∧ ‖spinProj (e : Amb n) x‖ < ε * ‖x‖) ↔
    (0 < height e (angular e x) ∧ ‖spinProj (e : Amb n) (angular e x : Amb n)‖ < ε) ∧
      0 < ‖x‖ ∧ ‖x‖ < 1
  rw [angular_coe _ _ hx, height_smul, proj_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), mul_pos_iff_of_pos_left (inv_pos.mpr hr),
    ← div_eq_inv_mul, div_lt_iff₀ hr]
  tauto

private theorem measurableSet_coneCap (e : Sph n) (ε : ℝ) : MeasurableSet (coneCap e ε) := by
  rw [coneCap_eq]
  exact ((measurableSet_graphCap e ε).preimage (measurable_angular e)).inter
    (measurableSet_puncturedBall _)

private theorem ambient_eq_of_coordinates (e : Sph n) {x z : Amb n}
    (hx : 0 < height e x) (hz : 0 < height e z)
    (hn : ‖x‖ = ‖z‖) (hp : spinProj (e : Amb n) x = spinProj (e : Amb n) z) : x = z := by
  have h₁ := norm_sq_proj e x
  rw [hn, hp, norm_sq_proj] at h₁
  have hh : height e x = height e z := by
    nlinarith [sq_nonneg (height e x - height e z)]
  rw [← axis_add_proj e x, ← axis_add_proj e z, hh, hp]

private theorem resize_injOn (e : Sph n) {ε t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    InjOn (resize e t) (coneCap e ε) := by
  have ha : |t| ≤ 1 := by rwa [abs_of_pos ht]
  intro x hx z hz heq
  apply ambient_eq_of_coordinates e hx.1 hz.1
  · calc
      _ = ‖resize e t x‖ := (norm_resize e ha hx.1).symm
      _ = ‖resize e t z‖ := congrArg norm heq
      _ = _ := norm_resize e ha hz.1
  · have hp := congrArg (spinProj (e : Amb n)) heq
    rw [proj_resize, proj_resize] at hp
    exact smul_right_injective _ ht.ne' hp

private theorem resize_coneCap_image (e : Sph n) {ε t : ℝ} (hε : ε ≤ 1 / 2)
    (ht : 0 < t) (ht' : t ≤ 1) : resize e t '' coneCap e ε = coneCap e (ε * t) := by
  have ha : |t| ≤ 1 := by rwa [abs_of_pos ht]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hn := norm_resize e ha hx.1
    refine ⟨?_, ?_, ?_⟩
    · rw [height_resize]
      exact Real.sqrt_pos.2 (radicand_pos e ha hx.1)
    · exact hn.trans_lt hx.2.1
    · rw [proj_resize, hn, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      simpa only [mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_left hx.2.2 ht
  · intro hz
    have hz0 : z ≠ 0 := by
      intro heq
      have hp := hz.1
      simp [heq, height] at hp
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzsmall : t⁻¹ * ‖spinProj (e : Amb n) z‖ < ε * ‖z‖ := by
      rw [← div_eq_inv_mul, div_lt_iff₀ ht, mul_right_comm ε]
      exact hz.2.2
    have hrad : 0 < radicand e t⁻¹ z := by
      rw [radicand_eq, ← mul_pow]
      have hlt : t⁻¹ * ‖spinProj (e : Amb n) z‖ < ‖z‖ :=
        hzsmall.trans_le (mul_le_of_le_one_left hnorm.le (by linarith))
      have h0 : 0 ≤ t⁻¹ * ‖spinProj (e : Amb n) z‖ := by positivity
      nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < ‖z‖ +
        t⁻¹ * ‖spinProj (e : Amb n) z‖ by linarith)]
    let x := resize e t⁻¹ z
    have hxp : 0 < height e x := by rw [height_resize]; exact Real.sqrt_pos.2 hrad
    have hxn : ‖x‖ = ‖z‖ := norm_resize_of_nonneg e hrad.le
    have hxc : x ∈ coneCap e ε := by
      refine ⟨hxp, hxn.trans_lt hz.2.1, ?_⟩
      rw [proj_resize, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), hxn]
      exact hzsmall
    refine ⟨x, hxc, ambient_eq_of_coordinates e ?_ hz.1 ?_ ?_⟩
    · rw [height_resize]
      exact Real.sqrt_pos.2 (radicand_pos e ha hxp)
    · exact (norm_resize e ha hxp).trans hxn
    · rw [proj_resize, show x = resize e t⁻¹ z from rfl, proj_resize, smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul]

def dilateSpin (e : Sph n) (t : ℝ) (v : Sph n) : Sph n :=
  angular e (resize e t (v : Amb n))

theorem measurable_dilateSpin (e : Sph n) (t : ℝ) : Measurable (dilateSpin e t) := by
  apply (measurable_angular e).comp
  have hc : Continuous (radicand e t) := ((continuous_height e).pow 2).add
    (continuous_const.mul ((continuous_proj e).norm.pow 2))
  have hr : Continuous (resize e t) :=
    ((Real.continuous_sqrt.comp hc).smul continuous_const).add
      ((continuous_proj e).const_smul t)
  exact hr.measurable.comp measurable_subtype_coe

theorem dilateSpin_coe (e : Sph n) {t : ℝ} (ht : |t| ≤ 1)
    {v : Sph n} (hv : 0 < height e v) :
    (dilateSpin e t v : Amb n) = resize e t (v : Amb n) := by
  have hn : ‖resize e t (v : Amb n)‖ = 1 := by rw [norm_resize e ht hv, norm_eq_of_mem_sphere]
  rw [dilateSpin, angular_coe _ _ (by rw [← norm_ne_zero_iff, hn]; exact one_ne_zero),
    hn, inv_one, one_smul]

private theorem angular_resize (e : Sph n) (t : ℝ) {x : Amb n} (hx : x ≠ 0) :
    angular e (resize e t x) = dilateSpin e t (angular e x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : x = ‖x‖ • (angular e x : Amb n) := by
    rw [angular_coe _ _ hx, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hc (y : Amb n) : angular e (‖x‖ • y) = angular e y := by
    by_cases hy : y = 0
    · simp [hy]
    · have hp := norm_pos_iff.mpr hy
      have hp' := smul_ne_zero hr.ne' hy
      apply Subtype.ext
      rw [angular_coe _ _ hp', angular_coe _ _ hy, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        smul_smul]
      congr 1
      field_simp
  rw [dilateSpin, ← hc (resize e t (angular e x : Amb n)), ← resize_smul e t hr.le, ← he]

private theorem measurable_profile (e : Sph n) (ε : ℝ) : Measurable (zonalProfile ε e) := by
  have hh := (continuous_height e).comp (continuous_subtype_val (p := fun q : Amb n =>
    q ∈ Metric.sphere (0 : Amb n) 1))
  have hp := ((continuous_proj e).comp (continuous_subtype_val
    (p := fun q : Amb n => q ∈ Metric.sphere (0 : Amb n) 1))).norm
  exact (((Real.smoothTransition.continuous.comp
    ((continuous_const.mul hh).sub continuous_const)).mul hh).mul
      ((expNegInvGlue.contDiff (n := 0)).continuous.comp
        (continuous_const.sub ((hp.pow 2).div_const _)))).measurable

private theorem lintegral_profile_cone (e : Sph n) {ε : ℝ} (hε : 0 < ε)
    (f : Sph n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, ENNReal.ofReal (zonalProfile ε e v) * f v ∂sphUnif n) =
      ((volume : Measure (Amb n)).toSphere univ)⁻¹ * (n : ℝ≥0∞) *
        ∫⁻ x in coneCap e ε, ENNReal.ofReal (zonalProfile ε e (angular e x)) * f (angular e x) := by
  have hfm : Measurable (fun v => ENNReal.ofReal (zonalProfile ε e v) * f v) :=
    (measurable_profile e ε).ennreal_ofReal.mul hf
  rw [lintegral_sphere e _ hfm]
  congr 1
  rw [coneCap_eq, ← Measure.restrict_restrict ((measurableSet_graphCap e ε).preimage
    (measurable_angular e))]
  symm
  apply setLIntegral_eq_of_support_subset
  intro x hx
  by_contra! hx'
  rw [Function.mem_support] at hx
  exact hx (by simp [zonalProfile_off_cap e hε hx'])

private theorem profile_resize_mul_height (e : Sph n) {ε t : ℝ}
    (hε : ε ≤ 1 / 2) (hε₀ : 0 < ε) (ht : 0 < t) (ht' : t ≤ 1)
    {x : Amb n} (hx : x ∈ coneCap e ε) :
    height e x / height e (resize e t x) *
        zonalProfile (ε * t) e (angular e (resize e t x)) =
      zonalProfile ε e (angular e x) := by
  let y := resize e t x
  have ht'' : |t| ≤ 1 := by rwa [abs_of_pos ht]
  have hrad := radicand_pos e ht'' hx.1
  have hypos : 0 < height e y := by rw [height_resize]; exact Real.sqrt_pos.2 hrad
  have hn : ‖y‖ = ‖x‖ := norm_resize e ht'' hx.1
  have hx0 : x ≠ 0 := by
    intro h
    have hh := hx.1
    simp [h, height] at hh
  have hy0 : y ≠ 0 := by rw [← norm_ne_zero_iff, hn, norm_ne_zero_iff]; exact hx0
  have hy : y ∈ coneCap e (ε * t) := by
    rw [← resize_coneCap_image e hε ht ht']
    exact ⟨x, hx, rfl⟩
  have hvx : angular e x ∈ graphCap e ε := by
    rw [coneCap_eq] at hx
    exact hx.1
  have hvy : angular e y ∈ graphCap e (ε * t) := by
    rw [coneCap_eq] at hy
    exact hy.1
  have hh : height e x / height e y * height e (angular e y) = height e (angular e x) := by
    rw [angular_coe _ _ hy0, angular_coe _ _ hx0, height_smul, height_smul, hn]
    field_simp [hypos.ne']
  have hp : ‖spinProj (e : Amb n) (angular e y : Amb n)‖ =
      t * ‖spinProj (e : Amb n) (angular e x : Amb n)‖ := by
    rw [angular_coe _ _ hy0, angular_coe _ _ hx0, proj_smul, proj_smul, hn,
      show y = resize e t x from rfl, proj_resize, smul_comm (‖x‖⁻¹) t, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
  have heps : ε * t ≤ 1 / 2 := (mul_le_of_le_one_right hε₀.le ht').trans hε
  change _ * zonalProfile _ _ (angular e y) = _
  rw [zonalProfile_on_cap e heps hvy, zonalProfile_on_cap e hε hvx, ← mul_assoc, hh, hp]
  congr 3
  field_simp [hε₀.ne', ht.ne']

theorem lintegral_profile_dilate (e : Sph n) {ε t : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 2)
    (ht : 0 < t) (ht' : t ≤ 1) (f : Sph n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, ENNReal.ofReal (zonalProfile (ε * t) e v) * f v ∂sphUnif n) =
      ENNReal.ofReal (t ^ (n - 1)) *
        ∫⁻ v, ENNReal.ofReal (zonalProfile ε e v) * f (dilateSpin e t v) ∂sphUnif n := by
  have ht'' : |t| ≤ 1 := by rwa [abs_of_pos ht]
  rw [lintegral_profile_cone e (mul_pos hε₀ ht) f hf,
    lintegral_profile_cone e hε₀ (fun v => f (dilateSpin e t v))
      (hf.comp (measurable_dilateSpin e t)), ← resize_coneCap_image e hε ht ht']
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_coneCap e ε)
    (f' := resizeDeriv e t)
    (fun x hx => (hasFDerivAt_resize e t x (radicand_pos e ht'' hx.1)).hasFDerivWithinAt)
    (resize_injOn e ht ht')]
  have hL : (∫⁻ x in coneCap e ε, ENNReal.ofReal |(resizeDeriv e t x).det| *
      (ENNReal.ofReal (zonalProfile (ε * t) e (angular e (resize e t x))) *
        f (angular e (resize e t x)))) =
        ENNReal.ofReal (t ^ (n - 1)) * ∫⁻ x in coneCap e ε,
          ENNReal.ofReal (zonalProfile ε e (angular e x)) *
            f (dilateSpin e t (angular e x)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_coneCap e ε)] with x hx
    have hrad := radicand_pos e ht'' hx.1
    have hht : 0 ≤ height e x / height e (resize e t x) := by
      rw [height_resize]
      exact div_nonneg hx.1.le (Real.sqrt_nonneg _)
    have hx0 : x ≠ 0 := by
      intro h
      have hh := hx.1
      simp [h, height] at hh
    rw [det_resizeDeriv e ht hrad, abs_of_nonneg (mul_nonneg (pow_nonneg ht.le _) hht),
      ENNReal.ofReal_mul (pow_nonneg ht.le _), mul_assoc, ← mul_assoc
        (ENNReal.ofReal (height e x / height e (resize e t x))),
      ← ENNReal.ofReal_mul hht, profile_resize_mul_height e hε hε₀ ht ht' hx,
      angular_resize e t hx0]
  rw [hL]
  ac_rfl

theorem continuous_profile (e : Sph n) (ε : ℝ) : Continuous (zonalProfile ε e) := by
  have hh := (continuous_height e).comp (continuous_subtype_val (p := fun q : Amb n =>
    q ∈ Metric.sphere (0 : Amb n) 1))
  have hp := ((continuous_proj e).comp (continuous_subtype_val
    (p := fun q : Amb n => q ∈ Metric.sphere (0 : Amb n) 1))).norm
  exact ((Real.smoothTransition.continuous.comp ((continuous_const.mul hh).sub
    continuous_const)).mul hh).mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp
      (continuous_const.sub ((hp.pow 2).div_const _)))

theorem profile_nonneg (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (v : Sph n) : 0 ≤ zonalProfile ε e v := by
  by_cases hv : v ∈ graphCap e ε
  · rw [zonalProfile_on_cap e hε' hv]
    exact mul_nonneg hv.1.le (expNegInvGlue.nonneg _)
  · rw [zonalProfile_off_cap e hε hv]

private def profileMeasure (e : Sph n) (ε : ℝ) : Measure (Sph n) :=
  (sphUnif n).withDensity fun v => ENNReal.ofReal (zonalProfile ε e v)

private theorem profileMeasure_mass (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    profileMeasure e ε univ = ENNReal.ofReal (∫ v, zonalProfile ε e v ∂sphUnif n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  rw [profileMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal
      ((continuous_profile e ε).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (.of_forall (profile_nonneg e hε hε'))]

theorem integral_profile_pos (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    0 < ∫ v, zonalProfile ε e v ∂sphUnif n := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : (sphUnif n).IsOpenPosMeasure := by
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  refine integral_pos_of_integrable_nonneg_nonzero (x := e) (continuous_profile e ε)
    ((continuous_profile e ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (profile_nonneg e hε hε') ?_
  have hp : spinProj (e : Amb n) (e : Amb n) = 0 := by simp [spinProj]
  have he : e ∈ graphCap e ε := by
    change 0 < height e e ∧ ‖spinProj (e : Amb n) (e : Amb n)‖ < ε
    simp [hp, hε]
  rw [zonalProfile_on_cap e hε' he, height_self, hp, norm_zero, zero_pow (by decide),
    zero_div, sub_zero, one_mul]
  exact (expNegInvGlue.pos_of_pos zero_lt_one).ne'

private theorem profileMeasure_resize (e : Sph n) {ε t : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 2)
    (ht : 0 < t) (ht' : t ≤ 1) :
    profileMeasure e (ε * t) =
      ENNReal.ofReal (t ^ (n - 1)) • (profileMeasure e ε).map (dilateSpin e t) := by
  classical
  ext s hs : 1
  have hm := measurable_dilateSpin e t
  rw [Measure.smul_apply, Measure.map_apply hm hs]
  simp only [profileMeasure, withDensity_apply _ hs, withDensity_apply _ (hs.preimage hm),
    smul_eq_mul]
  have h := lintegral_profile_dilate e hε₀ hε ht ht'
    (s.indicator fun _ => 1) (measurable_const.indicator hs)
  have hleft (v : Sph n) : ENNReal.ofReal (zonalProfile (ε * t) e v) *
      s.indicator (fun _ => 1) v =
      s.indicator (fun z => ENNReal.ofReal (zonalProfile (ε * t) e z)) v := by
    by_cases hv : v ∈ s <;> simp [hv]
  -- The pullback indicator restricts the input integral to the inverse image.
  have hfun (v : Sph n) : ENNReal.ofReal (zonalProfile ε e v) *
      s.indicator (fun _ => 1) (dilateSpin e t v) =
      (dilateSpin e t ⁻¹' s).indicator (fun z => ENNReal.ofReal (zonalProfile ε e z)) v := by
    by_cases hv : dilateSpin e t v ∈ s <;> simp [hv]
  simpa only [hleft, lintegral_indicator hs, hfun, lintegral_indicator (hs.preimage hm)] using h

@[expose] def zonalLaw (e : Sph n) (ε : ℝ) : Measure (Sph n) :=
  (sphUnif n).withDensity fun v => ENNReal.ofReal (zonalDensity ε e v)

theorem continuous_zonalDensity (e : Sph n) (ε : ℝ) : Continuous (zonalDensity ε e) :=
  (continuous_profile e ε).div_const _

theorem nonneg_zonalDensity (e : Sph n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (v : Sph n) : 0 ≤ zonalDensity ε e v :=
  div_nonneg (profile_nonneg e hε hε' v) (integral_profile_pos e hε hε').le

private theorem zonalLaw_eq_normalize (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    zonalLaw e ε = SigmaModel.normalize (profileMeasure e ε) := by
  let z := ∫ v, zonalProfile ε e v ∂sphUnif n
  have hz : 0 < z := integral_profile_pos e hε hε'
  have he (v : Sph n) : ENNReal.ofReal (zonalDensity ε e v) =
      (ENNReal.ofReal z)⁻¹ * ENNReal.ofReal (zonalProfile ε e v) := by
    change ENNReal.ofReal (zonalProfile ε e v / z) = _
    rw [ENNReal.ofReal_div_of_pos hz, ENNReal.div_eq_inv_mul]
  change (sphUnif n).withDensity (fun v => ENNReal.ofReal (zonalDensity ε e v)) =
    (profileMeasure e ε univ)⁻¹ • profileMeasure e ε
  rw [funext he, profileMeasure_mass e hε hε']
  exact withDensity_smul _ (measurable_profile e ε).ennreal_ofReal

theorem zonalLaw_probability (e : Sph n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    IsProbabilityMeasure (zonalLaw e ε) := by
  refine ⟨?_⟩
  rw [zonalLaw_eq_normalize e hε hε', SigmaModel.normalize, Measure.smul_apply, smul_eq_mul,
    profileMeasure_mass e hε hε']
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (integral_profile_pos e hε hε'))
    ENNReal.ofReal_ne_top

theorem zonalLaw_ae_cap (e : Sph n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ v ∂zonalLaw e ε, v ∈ graphCap e ε := by
  rw [ae_iff]
  change zonalLaw e ε (graphCap e ε)ᶜ = 0
  rw [zonalLaw, withDensity_apply _ (measurableSet_graphCap e ε).compl]
  apply (lintegral_eq_zero_iff'
    (continuous_zonalDensity e ε).measurable.ennreal_ofReal.aemeasurable).2
  filter_upwards [ae_restrict_mem (measurableSet_graphCap e ε).compl] with v hv
  simp [zonalDensity, zonalProfile_off_cap e hε hv]

theorem measurePreserving_dilateSpin (e : Sph n) {ε t : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1) :
    MeasurePreserving (dilateSpin e t) (zonalLaw e ε) (zonalLaw e (ε * t)) := by
  have hε' : ε * t ≤ 1 / 2 := (mul_le_of_le_one_right hε₀.le ht').trans hε
  have hm := measurable_dilateSpin e t
  refine ⟨hm, ?_⟩
  let μ := profileMeasure e ε
  let c := ENNReal.ofReal (t ^ (n - 1))
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht _)
  have hc' : c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [zonalLaw_eq_normalize e hε₀ hε, zonalLaw_eq_normalize e (mul_pos hε₀ ht) hε',
    profileMeasure_resize e hε₀ hε ht ht', SigmaModel.normalize, SigmaModel.normalize,
    Measure.map_smul _ hm.aemeasurable]
  change (μ univ)⁻¹ • μ.map (dilateSpin e t) =
    ((c • μ.map (dilateSpin e t)) univ)⁻¹ • c • μ.map (dilateSpin e t)
  rw [Measure.smul_apply, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    smul_eq_mul, ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), smul_smul]
  rw [show (c⁻¹ * (μ univ)⁻¹) * c = (μ univ)⁻¹ by
    rw [mul_right_comm, ENNReal.inv_mul_cancel hc hc', one_mul]]

end

end SigmaModel.Bg.ZonalWeighted
