module

public import SigmaModel.Defs.Moves.Rules
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Smoothing on products of spheres by cap kernels (P2:L1736, L1740, L1760)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

A bounded measurable function of the spins is averaged against the product of normalized
smooth cap kernels of radius `w`. The result is smooth with jets of order `m` at most
`(|X| E / w^(n+2))^m`, where `E` depends on `n` and `m` only: the undifferentiated factors
have mass one. It commutes with rotations and with injective maps of the sites.
-/

public section

open MeasureTheory SigmaModel.Compact Set
open scoped Pointwise

namespace SigmaModel.CapSmooth

variable {n : ℕ}

/-! ### The kernel -/

/-- The decreasing bump, positive exactly below one. -/
@[expose] noncomputable def bump (t : ℝ) : ℝ := Real.smoothTransition (1 - t)

/-- A globally smooth extension of `v ↦ v / ‖v‖` from `‖v‖ ≥ 1/2`. -/
@[expose] noncomputable def rad (v : Amb n) : Amb n :=
  (Real.smoothTransition (8 * ‖v‖ ^ 2 - 1) * (Real.sqrt (‖v‖ ^ 2))⁻¹) • v

/-- The cap kernel before normalization. -/
@[expose] noncomputable def cap (w : ℝ) (v p : Amb n) : ℝ := bump (‖rad v - p‖ ^ 2 / w ^ 2)

theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := Real.smoothTransition.nonneg _

theorem bump_le_one (t : ℝ) : bump t ≤ 1 := Real.smoothTransition.le_one _

theorem bump_eq_zero {t : ℝ} (h : 1 ≤ t) : bump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_bump : ContDiff ℝ (⊤ : ℕ∞) bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem rad_eq {v : Amb n} (h : 1 / 4 ≤ ‖v‖ ^ 2) : rad v = ‖v‖⁻¹ • v := by
  rw [rad, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    Real.sqrt_sq (norm_nonneg v)]

theorem rad_unit {v : Amb n} (h : ‖v‖ = 1) : rad v = v := by
  rw [rad_eq (by rw [h]; norm_num), h, inv_one, one_smul]

theorem contDiff_rad : ContDiff ℝ (⊤ : ℕ∞) (rad : Amb n → Amb n) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  have hsq : ContDiff ℝ (⊤ : ℕ∞) fun v : Amb n => ‖v‖ ^ 2 := contDiff_norm_sq ℝ
  by_cases h : ‖v‖ ^ 2 < 1 / 8
  · have he : (rad : Amb n → Amb n) =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [(isOpen_lt hsq.continuous continuous_const).mem_nhds h] with u hu
      replace hu : ‖u‖ ^ 2 < 1 / 8 := hu
      rw [rad, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have h0 : ‖v‖ ^ 2 ≠ 0 := by
      have : (0 : ℝ) < ‖v‖ ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
      exact this.ne'
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Amb n => Real.sqrt (‖v‖ ^ 2)) v :=
      hsq.contDiffAt.sqrt h0
    have h2 : Real.sqrt (‖v‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (sq_nonneg _) h0.symm)).ne'
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun v : Amb n => Real.smoothTransition (8 * ‖v‖ ^ 2 - 1)) v :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul hsq).sub contDiff_const)).contDiffAt
    exact (h3.mul (h1.inv h2)).smul contDiffAt_id

theorem contDiff_cap (w : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : Amb n × Amb n => cap w z.1 z.2 := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun z : Amb n × Amb n => rad z.1 - z.2 :=
    (contDiff_rad.comp contDiff_fst).sub contDiff_snd
  exact contDiff_bump.comp ((h.norm_sq ℝ).div_const _)

theorem contDiff_cap_left (w : ℝ) (p : Amb n) :
    ContDiff ℝ (⊤ : ℕ∞) fun v : Amb n => cap w v p := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun v : Amb n => rad v - p := contDiff_rad.sub contDiff_const
  exact contDiff_bump.comp ((h.norm_sq ℝ).div_const _)

theorem continuous_cap_right (w : ℝ) (v : Amb n) : Continuous fun p : Amb n => cap w v p := by
  have h : Continuous fun p : Amb n => rad v - p := continuous_const.sub continuous_id
  exact contDiff_bump.continuous.comp ((h.norm.pow 2).div_const _)

theorem cap_nonneg (w : ℝ) (v p : Amb n) : 0 ≤ cap w v p := bump_nonneg _

theorem cap_le_one (w : ℝ) (v p : Amb n) : cap w v p ≤ 1 := bump_le_one _

/-- At a unit vector the kernel vanishes outside the closed cap. -/
theorem norm_le_of_cap_ne_zero {w : ℝ} (hw : 0 < w) {v p : Amb n} (hv : ‖v‖ = 1)
    (h : cap w v p ≠ 0) : ‖p - v‖ ≤ w := by
  by_contra hc
  push Not at hc
  apply h
  apply bump_eq_zero
  rw [rad_unit hv, norm_sub_rev, one_le_div (by positivity)]
  exact pow_le_pow_left₀ hw.le hc.le 2

/-! ### The normalization -/

/-- The mass of a cap. It does not depend on its centre. -/
@[expose] noncomputable def capMass (n : ℕ) (w : ℝ) : ℝ :=
  ⨆ q : Sph n, ∫ p : Sph n, cap w (q : Amb n) (p : Amb n) ∂sphUnif n

theorem continuous_cap_sph (w : ℝ) (v : Amb n) :
    Continuous fun p : Sph n => cap w v (p : Amb n) :=
  (continuous_cap_right w v).comp continuous_subtype_val

theorem integral_cap_rot (w : ℝ) (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Sph n) :
    (∫ p : Sph n, cap w (a (q : Amb n)) (p : Amb n) ∂sphUnif n) =
      ∫ p : Sph n, cap w (q : Amb n) (p : Amb n) ∂sphUnif n := by
  have hm := Bg.SphereUniform.proof n a
  have hc := continuous_cap_sph w (a (q : Amb n))
  conv_lhs => rw [← hm.map_eq]
  rw [integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hq : ‖(q : Amb n)‖ = 1 := norm_eq_of_mem_sphere q
  have hq' : ‖a (q : Amb n)‖ = 1 := by rw [a.norm_map, hq]
  change cap w (a (q : Amb n)) (a (p : Amb n)) = cap w (q : Amb n) (p : Amb n)
  unfold cap
  rw [rad_unit hq, rad_unit hq', ← map_sub, a.norm_map]

theorem integral_cap (w : ℝ) (q : Sph n) :
    (∫ p : Sph n, cap w (q : Amb n) (p : Amb n) ∂sphUnif n) = capMass n w := by
  have h : ∀ q' : Sph n, (∫ p : Sph n, cap w (q' : Amb n) (p : Amb n) ∂sphUnif n) =
      ∫ p : Sph n, cap w (q : Amb n) (p : Amb n) ∂sphUnif n := by
    intro q'
    have hq : ‖(q : Amb n)‖ = ‖(q' : Amb n)‖ := by
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    have := integral_cap_rot w (Submodule.reflection (ℝ ∙ ((q : Amb n) - q'))ᗮ) q
    rwa [Submodule.reflection_sub hq] at this
  have : Nonempty (Sph n) := ⟨q⟩
  rw [capMass]
  simp only [h, ciSup_const]

/-- A polynomial lower bound of the uniform measure of a cap, by the cone over it. -/
theorem sphUnif_cap_ge (hn : 0 < n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (q : Sph n) :
    (r / 8) ^ n ≤ (sphUnif n).real {p : Sph n | ‖(p : Amb n) - q‖ < r} := by
  have hfr : Module.finrank ℝ (Amb n) = n := finrank_euclideanSpace_fin
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Amb n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set S : Set (Sph n) := {p : Sph n | ‖(p : Amb n) - q‖ < r}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  have hq : ‖(q : Amb n)‖ = 1 := norm_eq_of_mem_sphere q
  have hsub : Metric.ball ((2 : ℝ)⁻¹ • (q : Amb n)) (r / 8) ⊆
      Ioo (0 : ℝ) 1 • Subtype.val '' S := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hc : ‖(2 : ℝ)⁻¹ • (q : Amb n)‖ = 1 / 2 := by
      rw [norm_smul, hq]
      norm_num
    have h1 := norm_le_norm_add_norm_sub' y ((2 : ℝ)⁻¹ • (q : Amb n))
    have h2 := norm_le_norm_add_norm_sub' ((2 : ℝ)⁻¹ • (q : Amb n)) y
    rw [norm_sub_rev] at h2
    have hlo : 1 / 2 - r / 8 < ‖y‖ := by linarith
    have hhi : ‖y‖ < 1 := by linarith
    have hy0 : 0 < ‖y‖ := by linarith
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
    let u : Sph n := ⟨‖y‖⁻¹ • y, by rwa [mem_sphere_zero_iff_norm]⟩
    refine Set.mem_smul.mpr ⟨‖y‖, ⟨hy0, hhi⟩, (u : Amb n), ⟨u, ?_, rfl⟩, ?_⟩
    swap
    · change ‖y‖ • (‖y‖⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
    change ‖‖y‖⁻¹ • y - (q : Amb n)‖ < r
    have e : ‖y‖⁻¹ • y - (q : Amb n) = ‖y‖⁻¹ • (y - ‖y‖ • (q : Amb n)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hy0.ne', one_smul]
    have h3 : ‖y - ‖y‖ • (q : Amb n)‖ ≤ 2 * ‖y - (2 : ℝ)⁻¹ • (q : Amb n)‖ := by
      have e3 : y - ‖y‖ • (q : Amb n) =
          (y - (2 : ℝ)⁻¹ • (q : Amb n)) + ((2 : ℝ)⁻¹ - ‖y‖) • (q : Amb n) := by
        rw [sub_smul]
        abel
      have e4 : |(2 : ℝ)⁻¹ - ‖y‖| ≤ ‖y - (2 : ℝ)⁻¹ • (q : Amb n)‖ := by
        have e5 := abs_norm_sub_norm_le ((2 : ℝ)⁻¹ • (q : Amb n)) y
        rw [hc, norm_sub_rev] at e5
        rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at e5 ⊢
        exact e5
      rw [e3, two_mul]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, hq, mul_one, Real.norm_eq_abs]
      exact e4
    rw [e, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, div_lt_iff₀ hy0]
    have h4 : r / 4 < r * ‖y‖ := by
      have : r * (1 / 4) < r * ‖y‖ := mul_lt_mul_of_pos_left (by linarith) hr
      linarith
    linarith
  have hvol : volume (Metric.ball ((2 : ℝ)⁻¹ • (q : Amb n)) (r / 8)) =
      ENNReal.ofReal ((r / 8) ^ n) * volume (Metric.ball (0 : Amb n) 1) := by
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), hfr]
  have hV0 : volume (Metric.ball (0 : Amb n) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume _ one_pos).ne'
  have hVt : volume (Metric.ball (0 : Amb n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have huniv : (volume : Measure (Amb n)).toSphere univ =
      n * volume (Metric.ball (0 : Amb n) 1) := by
    rw [Measure.toSphere_apply_univ, hfr]
  have hcone : (n : ENNReal) * (ENNReal.ofReal ((r / 8) ^ n) *
      volume (Metric.ball (0 : Amb n) 1)) ≤ (volume : Measure (Amb n)).toSphere S := by
    rw [Measure.toSphere_apply' _ hS, hfr, ← hvol]
    gcongr
  have hmain : ENNReal.ofReal ((r / 8) ^ n) ≤ sphUnif n S := by
    have hn0 : (n : ENNReal) ≠ 0 := by
      exact_mod_cast hn.ne'
    have hne : (n : ENNReal) * volume (Metric.ball (0 : Amb n) 1) ≠ 0 := mul_ne_zero hn0 hV0
    have hnt : (n : ENNReal) * volume (Metric.ball (0 : Amb n) 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hVt
    rw [sphUnif, SigmaModel.normalize, Measure.smul_apply, smul_eq_mul, huniv]
    refine le_trans ?_ (mul_le_mul_right hcone _)
    rw [show (n : ENNReal) * (ENNReal.ofReal ((r / 8) ^ n) * volume (Metric.ball (0 : Amb n) 1))
      = ENNReal.ofReal ((r / 8) ^ n) * ((n : ENNReal) * volume (Metric.ball (0 : Amb n) 1)) by
        ring, mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hne hnt, one_mul]
  have := isProbabilityMeasure_sphUnif hn
  have h8 := ENNReal.toReal_mono (measure_ne_top (sphUnif n) S) hmain
  rw [ENNReal.toReal_ofReal (by positivity)] at h8
  exact h8

/-- The lower bound of the cap mass. -/
theorem capMass_ge (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    bump (1 / 2) * (w / 16) ^ n ≤ capMass n w := by
  have := isProbabilityMeasure_sphUnif hn
  let q : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  have hq : ‖(q : Amb n)‖ = 1 := norm_eq_of_mem_sphere q
  set S : Set (Sph n) := {p : Sph n | ‖(p : Amb n) - q‖ < w / 2}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  have h1 := sphUnif_cap_ge hn (r := w / 2) (by positivity) (by linarith) q
  have hi : Integrable (fun p : Sph n => cap w (q : Amb n) (p : Amb n)) (sphUnif n) :=
    Integrable.of_bound (continuous_cap_sph w _).aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (cap_nonneg _ _ _)]
      exact cap_le_one _ _ _)
  have h2 : ∀ p : Sph n,
      S.indicator (fun _ => bump (1 / 2)) p ≤ cap w (q : Amb n) (p : Amb n) := by
    intro p
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      unfold cap bump
      apply Real.smoothTransition.monotone
      refine sub_le_sub_left ?_ 1
      rw [rad_unit hq, norm_sub_rev, div_le_iff₀ (by positivity)]
      have h3 : ‖(p : Amb n) - q‖ ^ 2 ≤ (w / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hp) 2
      nlinarith
    · rw [indicator_of_notMem hp]
      exact cap_nonneg _ _ _
  have h4 := integral_mono ((integrable_const _).indicator hS) hi h2
  rw [integral_indicator_const _ hS, smul_eq_mul, integral_cap, mul_comm] at h4
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (bump_nonneg _)) h4
  refine le_trans ?_ h1
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem bump_half_pos : 0 < bump (1 / 2) :=
  Real.smoothTransition.pos_of_pos (by norm_num)

theorem capMass_pos (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) : 0 < capMass n w :=
  lt_of_lt_of_le (mul_pos bump_half_pos (pow_pos (by positivity) _)) (capMass_ge hn hw hw1)

end SigmaModel.CapSmooth
