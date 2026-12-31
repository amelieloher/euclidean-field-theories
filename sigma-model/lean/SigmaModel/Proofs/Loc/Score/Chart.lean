module

public import SigmaModel.Statements.Loc.ChordScore
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
import Mathlib.Tactic.FieldSimp

/-! Positive chart velocities for `LocChordScore`, L3041, L3050–L3064. -/

public section

namespace SigmaModel.LocScore

open Bg ContinuousLinearMap

variable {n : ℕ}

/-- The scaled tangential coordinate in the chart at `e`. -/
@[expose] noncomputable def chartCoord (b : ℝ) (e : Sph n) (q : Amb n) : Amb n :=
  Real.sqrt b • spinProj e q

/-- The chart projection, as an ambient linear map. -/
@[expose] noncomputable def chartLinear (b : ℝ) (e : Sph n) : Amb n →L[ℝ] Amb n :=
  Real.sqrt b • (ContinuousLinearMap.id ℝ (Amb n) -
    (innerSL ℝ (e : Amb n)).smulRight (e : Amb n))

theorem chartLinear_apply (b : ℝ) (e : Sph n) (q : Amb n) :
    chartLinear b e q = chartCoord b e q := by
  simp [chartLinear, chartCoord, spinProj]

/-- Ambient velocity of the single-spin chart curve. -/
@[expose] noncomputable def chartVelocity (b : ℝ) (e q : Sph n) (d : Amb n) : Amb n :=
  (Real.sqrt b)⁻¹ • d -
    (inner ℝ (chartCoord b e q) d / (b * inner ℝ (e : Amb n) q)) • (e : Amb n)

/-- Rotation realizing a prescribed positive chart velocity. -/
@[expose] noncomputable def chartGenerator (b : ℝ) (e q : Sph n) (d : Amb n) : Amb n →L[ℝ] Amb n :=
  spinGenerator q (chartVelocity b e q d)

theorem spinNorm (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using q.property

theorem spinInner (q : Sph n) : inner ℝ (q : Amb n) q = 1 := by
  rw [real_inner_self_eq_norm_sq, spinNorm, one_pow]

theorem chartGenerator_skew (b : ℝ) (e q : Sph n) (d : Amb n) :
    SpinSkew (chartGenerator b e q d) := by
  intro u v
  simp only [chartGenerator, spinGenerator, sub_apply, smulRight_apply, innerSL_apply_apply,
    inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm u (q : Amb n), real_inner_comm u (chartVelocity b e q d)]
  ring

theorem chartVelocity_tangent {b : ℝ} (hb : 0 < b) {e q : Sph n} {d : Amb n}
    (hd : inner ℝ (e : Amb n) d = 0) (hξ : 0 < inner ℝ (e : Amb n) q) :
    inner ℝ (q : Amb n) (chartVelocity b e q d) = 0 := by
  have hroot := Real.sqrt_pos.2 hb
  have hs := Real.sq_sqrt hb.le
  have hproj : inner ℝ (chartCoord b e q) d = Real.sqrt b * inner ℝ (q : Amb n) d := by
    simp [chartCoord, spinProj, inner_sub_left, real_inner_smul_left, hd]
  have he : inner ℝ (q : Amb n) e = inner ℝ (e : Amb n) q := real_inner_comm _ _
  rw [chartVelocity, inner_sub_right, real_inner_smul_right, real_inner_smul_right, he, hproj]
  field_simp [hroot.ne', hb.ne', hξ.ne']
  linear_combination -(inner ℝ (q : Amb n) d) * hs

theorem chartGenerator_apply {b : ℝ} (hb : 0 < b) {e q : Sph n} {d : Amb n}
    (hd : inner ℝ (e : Amb n) d = 0) (hξ : 0 < inner ℝ (e : Amb n) q) :
    chartGenerator b e q d q = chartVelocity b e q d := by
  simp only [chartGenerator, spinGenerator, sub_apply, smulRight_apply, innerSL_apply_apply,
    spinInner, one_smul]
  rw [real_inner_comm, chartVelocity_tangent hb hd hξ, zero_smul, sub_zero]

theorem spinProj_sq (e : Sph n) (q : Amb n) :
    ‖spinProj e q‖ ^ 2 = ‖q‖ ^ 2 - (inner ℝ (e : Amb n) q) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [spinProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, spinInner, mul_one]
  rw [real_inner_comm q (e : Amb n)]
  ring

theorem spinProj_norm (e : Sph n) (q : Amb n) : ‖spinProj e q‖ ≤ ‖q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [spinProj_sq]
  linarith [sq_nonneg (inner ℝ (e : Amb n) q)]

theorem chartCoord_norm (b : ℝ) (e q : Sph n) : ‖chartCoord b e q‖ ≤ Real.sqrt b := by
  rw [chartCoord, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  grw [spinProj_norm, spinNorm, mul_one]

theorem chartHeight_upper (e q : Sph n) : inner ℝ (e : Amb n) q ≤ 1 := by
  have h := abs_real_inner_le_norm (e : Amb n) (q : Amb n)
  rw [spinNorm, spinNorm, one_mul] at h
  exact (le_abs_self _).trans h

theorem chartHeight_deficit {b : ℝ} (hb : 0 < b) {e q : Sph n}
    (hξ : 0 ≤ inner ℝ (e : Amb n) q) :
    1 - inner ℝ (e : Amb n) q ≤ ‖chartCoord b e q‖ ^ 2 / b := by
  rw [chartCoord, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hb.le, mul_div_cancel_left₀ _ hb.ne', spinProj_sq, spinNorm, one_pow]
  nlinarith [mul_nonneg hξ (sub_nonneg.mpr (chartHeight_upper e q))]

theorem chartVelocity_norm {b : ℝ} (hb : 0 < b) {e q : Sph n} (d : Amb n)
    (hξ : 1 / 2 ≤ inner ℝ (e : Amb n) q) :
    ‖chartVelocity b e q d‖ ≤ 3 * (Real.sqrt b)⁻¹ * ‖d‖ := by
  have hz := chartCoord_norm b e q
  have hr := Real.sqrt_pos.2 hb
  have hpos : 0 < b * inner ℝ (e : Amb n) q :=
    mul_pos hb (lt_of_lt_of_le (by norm_num) hξ)
  have hi : |inner ℝ (chartCoord b e q) d| ≤ Real.sqrt b * ‖d‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hden : 0 < b / 2 := half_pos hb
  have hbound : |inner ℝ (chartCoord b e q) d| / (b * inner ℝ (e : Amb n) q) ≤
      2 * (Real.sqrt b)⁻¹ * ‖d‖ := by
    calc
      _ ≤ Real.sqrt b * ‖d‖ / (b / 2) :=
        div_le_div₀ (by positivity) hi hden (by nlinarith [mul_le_mul_of_nonneg_left hξ hb.le])
      _ = _ := by
        field_simp [hr.ne', hb.ne']
        nlinarith [congrArg (fun u : ℝ => u * ‖d‖) (Real.sq_sqrt hb.le)]
  unfold chartVelocity
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, spinNorm, mul_one, Real.norm_eq_abs, abs_div,
    abs_of_pos hpos, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  linarith

theorem chartGenerator_norm {b : ℝ} (hb : 0 < b) {e q : Sph n} (d : Amb n)
    (hξ : 1 / 2 ≤ inner ℝ (e : Amb n) q) :
    ‖chartGenerator b e q d‖ ≤ 6 * (Real.sqrt b)⁻¹ * ‖d‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [chartGenerator, spinGenerator, sub_apply, smulRight_apply, innerSL_apply_apply]
  have h := chartVelocity_norm hb d hξ
  calc
    _ ≤ ‖inner ℝ (q : Amb n) v • chartVelocity b e q d‖ +
        ‖inner ℝ (chartVelocity b e q d) v • (q : Amb n)‖ := norm_sub_le _ _
    _ ≤ (‖v‖ * ‖chartVelocity b e q d‖) + (‖chartVelocity b e q d‖ * ‖v‖) := by
      simp only [norm_smul, Real.norm_eq_abs, spinNorm, mul_one]
      have hq := abs_real_inner_le_norm (q : Amb n) v
      rw [spinNorm, one_mul] at hq
      exact add_le_add (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
        (abs_real_inner_le_norm _ _)
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg v)]

section Curve

variable {G : Type*}

/-- A singleton rotation path with a real parameter. -/
@[expose] noncomputable def siteCurve (j : G) (A : Amb n →L[ℝ] Amb n) (q : Config G n) (t : ℝ) :
    Config G n := locSpinFlow [(j, A)] (fun _ => t) q

open Classical in
theorem siteCurve_apply (j : G) {A : Amb n →L[ℝ] Amb n} (hA : SpinSkew A)
    (q : Config G n) (t : ℝ) (x : G) :
    (siteCurve j A q t x : Amb n) =
      if x = j then NormedSpace.exp (t • A) (q j : Amb n) else (q x : Amb n) := by
  classical
  unfold siteCurve locSpinFlow
  dsimp only [Bg.rotFlow]
  by_cases hx : x = j
  · subst x
    simp [ambientConfig, rotationExp_norm A hA]
  · simp [ambientConfig, hx]

theorem siteCurve_zero (j : G) {A : Amb n →L[ℝ] Amb n} (hA : SpinSkew A) (q : Config G n) :
    siteCurve j A q 0 = q := by
  classical
  funext x
  apply Subtype.ext
  by_cases hx : x = j
  · subst x
    rw [siteCurve_apply j hA, ite_eq_left rfl, rotationExp_zero]
    rfl
  · rw [siteCurve_apply j hA, ite_eq_right hx]

open Classical in
theorem hasDerivAt_siteCurve (j : G) {A : Amb n →L[ℝ] Amb n} (hA : SpinSkew A)
    (q : Config G n) (x : G) :
    HasDerivAt (fun t => (siteCurve j A q t x : Amb n)) (if x = j then A (q j) else 0) 0 := by
  classical
  simp only [siteCurve_apply j hA]
  split_ifs
  · have h := hasDerivAt_rotationExp_apply A 0 (q j)
    rw [rotationExp_zero] at h
    exact h
  · exact hasDerivAt_const 0 (q x : Amb n)

/-- Identify the ordered derivative of a singleton word from the real rotation parameter. -/
theorem wordDeriv_singleton (j : G) (A : Amb n →L[ℝ] Amb n)
    (q : Config G n) (F : Config G n → ℝ) {v : ℝ}
    (hF : HasDerivAt (fun t => F (siteCurve j A q t)) v 0) :
    locWordDeriv [(j, A)] F q = v := by
  let P : (Fin 1 → ℝ) →L[ℝ] ℝ := proj 0
  have hd := hF.comp_hasFDerivAt (0 : Fin 1 → ℝ) P.hasFDerivAt
  have he : (fun t : Fin 1 → ℝ => F (locSpinFlow [(j, A)] t q)) =
      (fun t => F (siteCurve j A q t)) ∘ P := by
    funext t
    have ht : t = fun _ => t 0 := funext fun i => congrArg t (Fin.eq_zero i)
    exact congrArg (fun s => F (locSpinFlow [(j, A)] s q)) ht
  unfold locWordDeriv
  change iteratedFDeriv ℝ 1 (fun t : Fin 1 → ℝ => F (locSpinFlow [(j, A)] t q)) 0
    (fun i => Pi.single i 1) = _
  rw [he, iteratedFDeriv_one_apply, hd.fderiv]
  simp [P]

open Classical in
/-- Chart velocities split into one tangent and one pole component. -/
theorem chartVelocity_pairing {b : ℝ} (hb : 0 < b) {e q : Sph n} {d : Amb n}
    (hd : inner ℝ (e : Amb n) d = 0) (hξ : 0 < inner ℝ (e : Amb n) q)
    (w : Amb n) :
    b * inner ℝ (chartVelocity b e q d) w =
      inner ℝ d (chartCoord b e w) -
      inner ℝ (chartCoord b e q) d * (inner ℝ (e : Amb n) w / inner ℝ (e : Amb n) q) := by
  have hs := Real.sq_sqrt hb.le
  have hr := Real.sqrt_pos.2 hb
  have he : inner ℝ d e = 0 := (real_inner_comm _ _).trans hd
  simp only [chartVelocity, inner_sub_left, real_inner_smul_left, chartCoord,
    real_inner_smul_right, spinProj, inner_sub_right, he, mul_zero, sub_zero]
  field_simp [hb.ne', hr.ne', hξ.ne']
  ring_nf
  rw [hs]
  ring

theorem wordDeriv_zero (j : G) (q : Config G n) (F : Config G n → ℝ) :
    locWordDeriv [(j, 0)] F q = 0 := by
  apply wordDeriv_singleton
  have h (t : ℝ) : siteCurve j (0 : Amb n →L[ℝ] Amb n) q t = q := by
    funext x
    apply Subtype.ext
    have hs : SpinSkew (0 : Amb n →L[ℝ] Amb n) := by intro u v; simp
    rw [siteCurve_apply j hs]
    by_cases hx : x = j
    · subst x
      have ht : t • (0 : Amb n →L[ℝ] Amb n) = 0 := by
        ext1 v
        simp only [smul_apply, zero_apply, smul_zero]
      rw [ite_eq_left rfl, ht, NormedSpace.exp_zero]
      rfl
    · rw [ite_eq_right hx]
  simpa only [h] using hasDerivAt_const (0 : ℝ) (F q)

end Curve

end SigmaModel.LocScore
