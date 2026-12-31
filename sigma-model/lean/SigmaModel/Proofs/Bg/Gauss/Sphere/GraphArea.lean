module

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

public import SigmaModel.Statements.Bg.Gauss.SphereChart
public import SigmaModel.Proofs.Bg.Gauss.Sphere.ConeVolume
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The one-site measure formula for `SphereGraphChart` (L3866–L3879).
Adapted from balaban-lean, `Balaban/LargeField/Base/SphereChart.lean` (Apache-2.0).
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace SigmaModel.Bg.SphereGraphArea

open SphereCone

noncomputable section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (e : E)

private abbrev perp (e : E) : Submodule ℝ E := (ℝ ∙ e)ᗮ

/-- The orthogonal projection `x ↦ x - ⟨e, x⟩ e` onto `e^⊥`, as an element of `E`. -/
private def perpProj (x : E) : E := x - inner ℝ e x • e

private theorem perpProj_mem (he : ‖e‖ = 1) (x : E) : perpProj e x ∈ perp e := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [perpProj, inner_sub_right, inner_smul_right, he]

/-- The projection onto `e^⊥` as an element of the subspace. -/
private def perpK (he : ‖e‖ = 1) (x : E) : perp e := ⟨perpProj e x, perpProj_mem e he x⟩

private theorem inner_eq_of_mem_perp {η : E} (h : η ∈ perp e) : inner ℝ e η = 0 :=
  (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h)

private theorem norm_coe_perp (ξ : perp e) : ‖(ξ : E)‖ = ‖ξ‖ := rfl

private theorem norm_sq_eq_inner_sq_add (he : ‖e‖ = 1) (x : E) :
    ‖x‖ ^ 2 = inner ℝ e x ^ 2 + ‖perpProj e x‖ ^ 2 := by
  have hx : x = inner ℝ e x • e + perpProj e x := by simp [perpProj]
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm,
    inner_eq_of_mem_perp e (perpProj_mem e he x), norm_smul, he]
  simp only [mul_zero, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The hemisphere graph chart `ξ ↦ √(1 - |ξ|²) e + ξ`. -/
private def hemiE (ξ : perp e) : E := Real.sqrt (1 - ‖ξ‖ ^ 2) • e + (ξ : E)

private theorem inner_hemiE (he : ‖e‖ = 1) (ξ : perp e) :
    inner ℝ e (hemiE e ξ) = Real.sqrt (1 - ‖ξ‖ ^ 2) := by
  rw [hemiE, inner_add_right, inner_eq_of_mem_perp e ξ.2, inner_smul_right,
    real_inner_self_eq_norm_sq, he]; simp

private theorem perpProj_hemiE (he : ‖e‖ = 1) (ξ : perp e) : perpProj e (hemiE e ξ) = ξ := by
  have h := inner_hemiE e he ξ
  show hemiE e ξ - inner ℝ e (hemiE e ξ) • e = ξ
  rw [h]; unfold hemiE; abel

private theorem norm_hemiE (he : ‖e‖ = 1) {ξ : perp e} (hξ : ‖ξ‖ ≤ 1) : ‖hemiE e ξ‖ = 1 := by
  have h := norm_sq_eq_inner_sq_add e he (hemiE e ξ)
  rw [inner_hemiE e he, perpProj_hemiE e he, Real.sq_sqrt (by nlinarith [norm_nonneg ξ]),
    norm_coe_perp] at h
  nlinarith [norm_nonneg (hemiE e ξ)]

private theorem continuous_perpK (he : ‖e‖ = 1) : Continuous (perpK e he) := by
  refine Continuous.subtype_mk ?_ _
  unfold perpProj
  fun_prop

/-- The hemisphere-chart preimage of a set of the sphere. -/
private def hemiSet (s : Set (Metric.sphere (0 : E) 1)) : Set (perp e) :=
  {ξ | ‖ξ‖ < 1 ∧ ∃ φ ∈ s, (φ : E) = hemiE e ξ}

/-- The open cone over the chart image of `T`. -/
private def coneE (he : ‖e‖ = 1) (T : Set (perp e)) : Set E :=
  {x | 0 < inner ℝ e x ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • perpK e he x ∈ T}

private theorem norm_perpK_lt (he : ‖e‖ = 1) {φ : E} (hφ : ‖φ‖ = 1) (h : 0 < inner ℝ e φ) :
    ‖perpK e he φ‖ < 1 := by
  have h1 := norm_sq_eq_inner_sq_add e he φ
  rw [hφ] at h1
  have h2 : ‖perpK e he φ‖ ^ 2 < 1 := by
    have : ‖perpK e he φ‖ = ‖perpProj e φ‖ := rfl
    rw [this]; nlinarith [sq_pos_of_pos h]
  nlinarith [norm_nonneg (perpK e he φ)]

private theorem hemiE_perpK (he : ‖e‖ = 1) {φ : E} (hφ : ‖φ‖ = 1) (h : 0 < inner ℝ e φ) :
    hemiE e (perpK e he φ) = φ := by
  have h1 := norm_sq_eq_inner_sq_add e he φ
  rw [hφ] at h1
  have h2 : Real.sqrt (1 - ‖perpK e he φ‖ ^ 2) = inner ℝ e φ := by
    have : ‖perpK e he φ‖ = ‖perpProj e φ‖ := rfl
    rw [this, show 1 - ‖perpProj e φ‖ ^ 2 = inner ℝ e φ ^ 2 by nlinarith]
    exact Real.sqrt_sq h.le
  unfold hemiE
  rw [h2]
  show inner ℝ e φ • e + perpProj e φ = φ
  simp [perpProj]

private theorem perpK_smul (he : ‖e‖ = 1) (t : ℝ) (x : E) :
    perpK e he (t • x) = t • perpK e he x := by
  apply Subtype.ext
  simp [perpK, perpProj, inner_smul_right, smul_sub, smul_smul]

private theorem cone_eq (he : ‖e‖ = 1) (s : Set (Metric.sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (s ∩ {φ | 0 < inner ℝ e (φ : E)})) =
      coneE e he (hemiSet e s) := by
  ext x
  rw [Set.mem_smul]
  constructor
  · rintro ⟨t, ht, _, ⟨φ, ⟨hφs, hφH⟩, rfl⟩, rfl⟩
    have hφ1 : ‖(φ : E)‖ = 1 := by simp
    have hH : 0 < inner ℝ e (φ : E) := hφH
    refine ⟨?_, ?_, ?_⟩
    · rw [inner_smul_right]; exact mul_pos ht.1 hH
    · rw [norm_smul, hφ1, Real.norm_of_nonneg ht.1.le]; simpa using ht.2
    · rw [perpK_smul, norm_smul, hφ1, Real.norm_of_nonneg ht.1.le]
      rw [smul_smul, mul_one, inv_mul_cancel₀ ht.1.ne', one_smul]
      refine ⟨norm_perpK_lt e he hφ1 hH, φ, hφs, ?_⟩
      exact (hemiE_perpK e he hφ1 hH).symm
  · rintro ⟨hx1, hx2, hx3⟩
    obtain ⟨hξ, ψ, hψs, hψ⟩ := hx3
    set t := ‖x‖ with ht
    have ht0 : 0 < t := by
      rcases (norm_nonneg x).lt_or_eq with h | h
      · exact h
      · exfalso
        have : x = 0 := norm_eq_zero.1 h.symm
        rw [this] at hx1; simp at hx1
    set ξ : perp e := t⁻¹ • perpK e he x with hξdef
    have hr : 0 < Real.sqrt (1 - ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg ξ])
    have hdec := norm_sq_eq_inner_sq_add e he x
    have hPx : ‖perpProj e x‖ = t * ‖ξ‖ := by
      rw [hξdef, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]
      have : ‖perpK e he x‖ = ‖perpProj e x‖ := rfl
      rw [this]; field_simp
    have hin : inner ℝ e x = t * Real.sqrt (1 - ‖ξ‖ ^ 2) := by
      have h2 : inner ℝ e x ^ 2 = (t * Real.sqrt (1 - ‖ξ‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg ξ])]
        rw [hPx] at hdec
        nlinarith
      exact (sq_eq_sq₀ hx1.le (by positivity)).1 h2
    refine ⟨t, ⟨ht0, hx2⟩, _, ⟨ψ, ⟨hψs, ?_⟩, rfl⟩, ?_⟩
    · show 0 < inner ℝ e (ψ : E)
      rw [hψ, inner_hemiE e he]; exact hr
    · rw [hψ]
      have hxe : x = inner ℝ e x • e + perpProj e x := by simp [perpProj]
      have hPx' : ((t • ξ : perp e) : E) = perpProj e x := by
        rw [hξdef, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; rfl
      unfold hemiE
      rw [smul_add, smul_smul, ← Submodule.coe_smul, hPx', ← hin]
      exact hxe.symm

private theorem continuous_hemiE : Continuous (hemiE e) := by
  unfold hemiE; fun_prop

private theorem hemiSet_subset_ball (s : Set (Metric.sphere (0 : E) 1)) :
    hemiSet e s ⊆ Metric.ball 0 1 := fun ξ hξ => by simpa using hξ.1

private theorem hemiE_ne_zero (he : ‖e‖ = 1) (ξ : perp e) : hemiE e ξ ≠ 0 := by
  intro h0
  have h1 : ξ = 0 := by
    have := perpProj_hemiE e he ξ
    rw [h0] at this
    apply Subtype.ext
    simpa [perpProj] using this.symm
  have h2 := inner_hemiE e he ξ
  rw [h0, h1] at h2
  simp at h2
/-- The chart as a point of the unit sphere (total: the radial normalization of the graph point,
which is the graph point itself on the open unit ball). -/
private def hemiPt (he : ‖e‖ = 1) (ξ : perp e) : Metric.sphere (0 : E) 1 :=
  ⟨‖hemiE e ξ‖⁻¹ • hemiE e ξ, by
    simp [norm_smul, (norm_ne_zero_iff.2 (hemiE_ne_zero e he ξ))]⟩

private theorem coe_hemiPt_of_lt (he : ‖e‖ = 1) {ξ : perp e} (hξ : ‖ξ‖ < 1) :
    (hemiPt e he ξ : E) = hemiE e ξ := by
  simp [hemiPt, norm_hemiE e he hξ.le]

private theorem continuous_hemiPt (he : ‖e‖ = 1) : Continuous (hemiPt e he) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_hemiE e).norm.inv₀ fun ξ => norm_ne_zero_iff.2 (hemiE_ne_zero e he ξ)).smul
    (continuous_hemiE e)

/-- The map `(η, a) ↦ η + a e` from `e^⊥ × ℝ` to `E`. -/
private noncomputable def splitMap (he : ‖e‖ = 1) : perp e × ℝ → E :=
  fun p => ((ℝ ∙ e).orthogonalDecomposition).symm
    (WithLp.toLp 2 (LinearIsometryEquiv.toSpanUnitSingleton e he p.2, p.1))

private theorem splitMap_apply (he : ‖e‖ = 1) (p : perp e × ℝ) :
    splitMap e he p = (p.1 : E) + p.2 • e := by
  simp [splitMap, add_comm]

private theorem inner_splitMap (he : ‖e‖ = 1) (p : perp e × ℝ) :
    inner ℝ e (splitMap e he p) = p.2 := by
  rw [splitMap_apply, inner_add_right, inner_eq_of_mem_perp e p.1.2, inner_smul_right,
    real_inner_self_eq_norm_sq, he]; simp

private theorem norm_sq_splitMap (he : ‖e‖ = 1) (p : perp e × ℝ) :
    ‖splitMap e he p‖ ^ 2 = p.2 ^ 2 + ‖(p.1 : E)‖ ^ 2 := by
  rw [splitMap_apply, norm_add_sq_real, real_inner_smul_right, real_inner_comm,
    inner_eq_of_mem_perp e p.1.2, norm_smul, he]
  simp; ring

private theorem perpK_splitMap (he : ‖e‖ = 1) (p : perp e × ℝ) :
    perpK e he (splitMap e he p) = p.1 := by
  apply Subtype.ext
  have h := inner_splitMap e he p
  rw [splitMap_apply] at h
  simp only [perpK, perpProj, splitMap_apply]
  rw [h]; simp

private theorem norm_splitMap (he : ‖e‖ = 1) (p : perp e × ℝ) :
    ‖splitMap e he p‖ = Real.sqrt (p.2 ^ 2 + ‖p.1‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (splitMap e he p)), norm_sq_splitMap, norm_coe_perp]

private theorem splitMap_preimage_coneE (he : ‖e‖ = 1) (T : Set (perp e)) :
    splitMap e he ⁻¹' coneE e he T = coneSet T := by
  ext p
  simp only [coneE, coneSet, mem_preimage, mem_ofPred_eq, inner_splitMap, norm_splitMap,
    perpK_splitMap]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem measurePreserving_splitMap (he : ‖e‖ = 1) :
    MeasurePreserving (splitMap e he) volume volume := by
  have h1 : MeasurePreserving
      (fun p : perp e × ℝ => (LinearIsometryEquiv.toSpanUnitSingleton e he p.2, p.1))
      volume volume := by
    have := (LinearIsometryEquiv.toSpanUnitSingleton e he).measurePreserving.prod
      (MeasurePreserving.id (volume : Measure (perp e)))
    exact this.comp (Measure.measurePreserving_swap)
  have h2 := (WithLp.volume_preserving_toLp (ℝ ∙ e) (perp e))
  have h3 := ((ℝ ∙ e).orthogonalDecomposition).symm.measurePreserving
  exact h3.comp (h2.comp h1)

private theorem measurableSet_coneE (he : ‖e‖ = 1) {T : Set (perp e)} (hT : MeasurableSet T) :
    MeasurableSet (coneE e he T) := by
  have hp : Measurable (perpK e he) := (continuous_perpK e he).measurable
  have hin : Continuous fun x : E => inner ℝ e x := continuous_const.inner continuous_id
  refine (measurableSet_lt measurable_const hin.measurable).inter
    ((measurableSet_lt measurable_norm measurable_const).inter
      (hT.preimage (measurable_norm.inv.smul hp)))

private theorem volume_coneE (he : ‖e‖ = 1) {T : Set (perp e)} (hT : MeasurableSet T) :
    volume (coneE e he T) = volume (coneSet T) := by
  rw [← splitMap_preimage_coneE e he T]
  exact ((measurePreserving_splitMap e he).measure_preimage
    (measurableSet_coneE e he hT).nullMeasurableSet).symm

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_hemiSet {s : Set (Metric.sphere (0 : E) 1)} (hs : MeasurableSet s) :
    MeasurableSet (hemiSet e s) := by
  have h1 : MeasurableSet (Subtype.val '' s : Set E) :=
    MeasurableSet.subtype_image (Metric.isClosed_sphere.measurableSet) hs
  have : hemiSet e s = {ξ : perp e | ‖ξ‖ < 1} ∩ hemiE e ⁻¹' (Subtype.val '' s) := by
    ext ξ; simp only [hemiSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_image]
  rw [this]
  exact (measurableSet_lt measurable_norm measurable_const).inter
    ((continuous_hemiE e).measurable h1)

/-- **The sphere measure on the open hemisphere is the graph measure of the chart**
(`toSphere_eq_graph`): for measurable `s` on the unit sphere of `E`, the surface measure of the part
of `s` in the open hemisphere `⟨e, φ⟩ > 0` is the integral of `(1 - |ξ|²)^{-1/2}` over the
chart coordinates `ξ ∈ e^⊥` of that part. -/
private theorem toSphere_hemisphere_apply (he : ‖e‖ = 1) {s : Set (Metric.sphere (0 : E) 1)}
    (hs : MeasurableSet s) :
    (volume : Measure E).toSphere (s ∩ {φ | 0 < inner ℝ e (φ : E)}) =
      ∫⁻ ξ in hemiSet e s, ENNReal.ofReal (1 / Real.sqrt (1 - ‖ξ‖ ^ 2)) := by
  have hin : Continuous fun x : E => inner ℝ e x := continuous_const.inner continuous_id
  have hH : MeasurableSet {φ : Metric.sphere (0 : E) 1 | 0 < inner ℝ e (φ : E)} :=
    measurableSet_lt measurable_const (hin.measurable.comp measurable_subtype_coe)
  rw [Measure.toSphere_apply' _ (hs.inter hH), cone_eq e he s,
    volume_coneE e he (measurableSet_hemiSet e hs), volume_coneSet_eq (measurableSet_hemiSet e hs),
    inter_eq_left.2 (hemiSet_subset_ball e s)]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (perp e) + 1 := by
    have h0 : 1 + Module.finrank ℝ (perp e) = Module.finrank ℝ E := by
      have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
      rwa [finrank_span_singleton (by rintro rfl; simp at he)] at this
    omega
  rw [hdim, ← mul_assoc]
  convert one_mul _
  rw [show ((Module.finrank ℝ (perp e) + 1 : ℕ) : ℝ≥0∞) =
    ENNReal.ofReal ((Module.finrank ℝ (perp e) : ℝ) + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one]
      simp, ← ENNReal.ofReal_mul (by positivity)]
  rw [mul_one_div_cancel (by positivity)]; simp

/-- The surface measure restricted to the open hemisphere is the image of the weighted Lebesgue
measure of the unit ball of `e^⊥` under the chart. -/
private theorem toSphere_restrict_hemisphere (he : ‖e‖ = 1) :
    ((volume : Measure E).toSphere).restrict {φ | 0 < inner ℝ e (φ : E)} =
      Measure.map (hemiPt e he)
        (((volume : Measure (perp e)).restrict (Metric.ball 0 1)).withDensity
          fun ξ => ENNReal.ofReal (1 / Real.sqrt (1 - ‖ξ‖ ^ 2))) := by
  have hin : Continuous fun x : E => inner ℝ e x := continuous_const.inner continuous_id
  have hH : MeasurableSet {φ : Metric.sphere (0 : E) 1 | 0 < inner ℝ e (φ : E)} :=
    measurableSet_lt measurable_const (hin.measurable.comp measurable_subtype_coe)
  ext s hs
  have hm := (continuous_hemiPt e he).measurable hs
  rw [Measure.restrict_apply hs, Measure.map_apply (continuous_hemiPt e he).measurable hs,
    withDensity_apply _ hm, Measure.restrict_restrict hm, toSphere_hemisphere_apply e he hs]
  congr 2
  ext ξ
  simp only [hemiSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball, dist_zero_right]
  symm
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, hemiPt e he ξ, h1, (coe_hemiPt_of_lt e he h2)⟩
  · rintro ⟨h2, φ, h3, h4⟩
    refine ⟨?_, h2⟩
    have : hemiPt e he ξ = φ := Subtype.ext ((coe_hemiPt_of_lt e he h2).trans h4.symm)
    rwa [this]

end Geometry

/-- One-site graph measure, with probability normalization and ambient image. -/
theorem map_restrict_graph {n : ℕ} (T : Sph n) :
    ((sphUnif n).restrict {q : Sph n | 0 < inner ℝ (T : Amb n) (q : Amb n)}).map
        (Subtype.val : Sph n → Amb n) =
      (((volume : Measure (SpinTangent T)).restrict (ball 0 1)).withDensity
        (fun z => ((volume : Measure (Amb n)).toSphere univ)⁻¹ *
          ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)).map (spinGraphChart T) := by
  have hT : ‖(T : Amb n)‖ = 1 := by simp
  let μ : Measure (SpinTangent T) := (volume : Measure (SpinTangent T)).restrict (ball 0 1)
  let w : SpinTangent T → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  let c := ((volume : Measure (Amb n)).toSphere univ)⁻¹
  change _ = (μ.withDensity (c • w)).map (spinGraphChart T)
  rw [sphUnif, normalize, Measure.restrict_smul, Measure.map_smul c
    (f := (Subtype.val : Sph n → Amb n)) measurable_subtype_coe.aemeasurable,
    withDensity_smul c hw, Measure.map_smul c]
  · congr 1
    rw [toSphere_restrict_hemisphere (T : Amb n) hT, Measure.map_map
      measurable_subtype_coe (continuous_hemiPt (T : Amb n) hT).measurable]
    simp only [one_div]
    apply Measure.map_congr
    filter_upwards [(withDensity_absolutelyContinuous μ w).ae_le
      (ae_restrict_mem (μ := volume) measurableSet_ball)] with z hz
    exact coe_hemiPt_of_lt (T : Amb n) hT (by simpa using hz)
  · exact (continuous_hemiE (T : Amb n)).measurable.aemeasurable

/-- The graph formula defines a continuous ambient map on the entire tangent plane. -/
theorem continuous_spinGraphChart {n : ℕ} (T : Sph n) : Continuous (spinGraphChart T) :=
  continuous_hemiE (T : Amb n)

end SigmaModel.Bg.SphereGraphArea

