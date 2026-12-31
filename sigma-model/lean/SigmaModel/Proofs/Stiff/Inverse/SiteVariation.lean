module

public import SigmaModel.Proofs.Stiff.Interpolation.Site
public import SigmaModel.Proofs.Stiff.Convexity.Derivatives

/-!
# ConditionalInverse: differentiation of the site potentials with a moving centre
P2:L2475–2489, P2:L2559–2562 and P2:L2576–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff ConditionalInterpolation
open scoped RealInnerProductSpace

noncomputable section

/-- First variation of the extended half chord in its centre coordinate. -/
@[expose] def chordVariation {d : ℕ} (χ : PassProfile (1/4) (1/2))
    (v v' u : Amb d) : ℝ :=
  (-⟪v,v'⟫ / Real.sqrt (1-‖v‖^2)) * (radial χ u - 1) - ⟪v',u⟫

/-- The centre is differentiated inside the chord. -/
theorem hasDerivAt_radialChord_centre {d : ℕ} (χ : PassProfile (1/4) (1/2))
    {v v' u : Amb d} {vpath : ℝ → Amb d} {t : ℝ}
    (hv : ‖v‖ < 1) (hpath : HasDerivAt vpath v' t) (hvpath : vpath t = v) :
    HasDerivAt (fun t => radialChord χ u (vpath t)) (chordVariation χ v v' u) t := by
  have h₀ : 0 < 1-‖v‖^2 := by nlinarith [norm_nonneg v]
  have hd := hpath.norm_sq
  rw [hvpath] at hd
  have hroot := (Real.hasDerivAt_sqrt (x := 1-‖vpath t‖^2) (by rw [hvpath]; exact h₀.ne')).comp
    t (hd.const_sub 1)
  have hlin := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hpath
  have hsign : (- (2 * ⟪v,v'⟫)) / (2 * Real.sqrt (1-‖v‖^2)) =
      -⟪v,v'⟫ / Real.sqrt (1-‖v‖^2) := by
    field_simp [Real.sqrt_ne_zero'.mpr h₀]
  have hh := ((hroot.const_sub 1).add (hroot.mul_const (radial χ u))).sub hlin
  have he : (fun t => radialChord χ u (vpath t)) =
      (fun t => 1-Real.sqrt (1-‖vpath t‖^2) +
        Real.sqrt (1-‖vpath t‖^2) * radial χ u - ⟪u,vpath t⟫) := by
    funext s
    rw [radialChord_eq, chordFn, real_inner_comm]
  rw [he]
  convert hh using 1
  · funext s
    rfl
  · simp only [chordVariation, innerSL_apply_apply, real_inner_comm u v', hvpath]
    rw [show 1 / (2 * Real.sqrt (1 - ‖v‖ ^ 2)) * -(2 * ⟪v,v'⟫) =
      -(2 * ⟪v,v'⟫) / (2 * Real.sqrt (1 - ‖v‖ ^ 2)) by ring, hsign]
    ring

/-- The derivative in the spin coordinate of the centre variation. -/
theorem fderiv_chordVariation {d : ℕ} (χ : PassProfile (1/4) (1/2))
    (v v' u h : Amb d) :
    fderiv ℝ (chordVariation χ v v') u h =
      (-⟪v,v'⟫ / Real.sqrt (1-‖v‖^2)) * fderiv ℝ (radial χ) u h - ⟪v', h⟫ := by
  have hr : Differentiable ℝ (radial χ : Amb d → ℝ) := radial_smooth.differentiable (by simp)
  have hh := (((hr u).hasFDerivAt.sub_const 1).const_mul
    (-⟪v,v'⟫ / Real.sqrt (1-‖v‖^2))).sub (innerSL ℝ v').hasFDerivAt
  change fderiv ℝ ((fun y => (-⟪v,v'⟫ / Real.sqrt (1-‖v‖^2)) * (radial χ y - 1)) -
    ⇑(innerSL ℝ v')) u h = _
  rw [hh.fderiv]
  rfl

/-- A mixed derivative of any smooth scalar penalty profile composed with the extended chord. -/
theorem siteVariation_deriv {d : ℕ} {χ : PassProfile (1/4) (1/2)}
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (v v' u h : Amb d) :
    fderiv ℝ (fun u => deriv f (chordFn χ v u) * chordVariation χ v v' u) u h =
      deriv (deriv f) (chordFn χ v u) * fderiv ℝ (chordFn χ v) u h * chordVariation χ v v' u +
        deriv f (chordFn χ v u) * fderiv ℝ (chordVariation χ v v') u h := by
  have hc := chord_polyJets (χ := χ) (v := v)
  have hd := (hf.of_le (show (1 : WithTop ℕ∞)+1 ≤ 2 by
    exact_mod_cast (show (1 : ℕ)+1 ≤ 2 by decide))).deriv'.differentiable one_ne_zero
  have hg : DifferentiableAt ℝ (chordVariation χ v v') u := by
    unfold chordVariation
    have hr := (radial_smooth (χ := χ) (d := d)).differentiable (by simp) u
    exact ((hr.sub_const 1).const_mul _).sub (innerSL ℝ v').differentiableAt
  have hh := (hd (chordFn χ v u)).hasDerivAt.comp_hasFDerivAt u
    (hc.1.differentiable (by simp) u).hasFDerivAt
  have hh' := hh.mul hg.hasFDerivAt
  change fderiv ℝ (deriv f ∘ chordFn χ v * chordVariation χ v v') u h = _
  rw [hh'.fderiv]
  simp only [add_apply, smul_eq_mul, smul_apply, Function.comp_apply]
  ring

private theorem radial_value_bound {d : ℕ} (χ : PassProfile (1/4) (1/2)) (u : Amb d) :
    |radial χ u| ≤ 2 * ‖u‖^2 := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => radial χ (t • u))
      (fderiv ℝ (radial χ) (t • u) u) (Set.Icc (0 : ℝ) 1) t := by
    intro t _
    have hF := (radial_smooth (χ := χ) (d := d)).differentiable (by simp) (t • u)
    simpa only [id_eq, one_smul, Function.comp_def] using
      (hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const u)).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖fderiv ℝ (radial χ) (t • u) u‖ ≤ 2 * ‖u‖^2 := by
    rw [Real.norm_eq_abs]
    apply (radial_fderiv_le (t • u) u).trans
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    have hh := mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg ‖u‖)
    nlinarith
  have hz : radial χ (0 : Amb d) = 0 := by simp [radial, radialProfile, ramp]
  simpa only [one_smul, zero_smul, hz, sub_zero, Real.norm_eq_abs] using
    (norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb)

/-- Bounds on the mixed directions of the radial site coordinates. -/
theorem chordVariation_bounds {d : ℕ} (χ : PassProfile (1/4) (1/2))
    (v v' u h : Amb d) (hv : ‖v‖ ≤ 1/8) :
    |chordVariation χ v v' u| ≤ 3 * (1+‖u‖)^2 * ‖v'‖ ∧
    |fderiv ℝ (chordVariation χ v v') u h| ≤ 3 * (1+‖u‖) * ‖v'‖ * ‖h‖ := by
  have hrt : (1/2 : ℝ) ≤ Real.sqrt (1-‖v‖^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg v])
  have hab : |-⟪v,v'⟫ / Real.sqrt (1-‖v‖^2)| ≤ ‖v'‖ := by
    have hrt' : 0 < Real.sqrt (1-‖v‖^2) := by linarith
    rw [abs_div, abs_neg, abs_of_nonneg hrt'.le, div_le_iff₀ hrt']
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  constructor
  · rw [chordVariation]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hr : |radial χ u - 1| ≤ 2 * ‖u‖^2 + 1 :=
      (abs_sub _ _).trans (add_le_add (radial_value_bound χ u) (by norm_num))
    refine (add_le_add (mul_le_mul hab hr (abs_nonneg _) (norm_nonneg v'))
      (abs_real_inner_le_norm _ _)).trans ?_
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v'),
      mul_nonneg (sq_nonneg ‖u‖) (norm_nonneg v'), norm_nonneg v']
  · rw [fderiv_chordVariation]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add
      (mul_le_mul hab (radial_fderiv_le u h) (abs_nonneg _) (norm_nonneg _))
      (abs_real_inner_le_norm _ _)).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v')) (norm_nonneg h),
      mul_nonneg (norm_nonneg v') (norm_nonneg h)]

/-- A mixed site derivative grows at most polynomially in the coordinate and profile jets. -/
theorem siteVariation_deriv_bound {d : ℕ} {χ : PassProfile (1/4) (1/2)}
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (v v' u h : Amb d) (hv : ‖v‖ ≤ 1/8) :
    let s := chordFn χ v u
    |fderiv ℝ (fun u => deriv f (chordFn χ v u) * chordVariation χ v v' u) u h| ≤
      (9 * |deriv (deriv f) s| + 3 * |deriv f s|) * (1+‖u‖)^3 * ‖v'‖ * ‖h‖ := by
  let s := chordFn χ v u
  let R := 1+‖u‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg u)
  have hc : |fderiv ℝ (chordFn χ v) u h| ≤ 3*R*‖h‖ :=
    (chord_fderiv_le hv u h).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [R]; linarith [norm_nonneg u]) (norm_nonneg _))
  obtain ⟨ha, hb⟩ := chordVariation_bounds χ v v' u h hv
  have hb' : |fderiv ℝ (chordVariation χ v v') u h| ≤ 3*R^3*‖v'‖*‖h‖ := by
    have hh : R ≤ R^3 := by simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1 ≤ 3)
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num)) (norm_nonneg _)) (norm_nonneg _))
  change |fderiv ℝ (fun u => deriv f (chordFn χ v u) * chordVariation χ v v' u) u h| ≤
    (9*|deriv (deriv f) s|+3*|deriv f s|)*R^3*‖v'‖*‖h‖
  rw [siteVariation_deriv f hf]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) ha (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hb' (abs_nonneg _))).trans_eq ?_
  dsimp only [s, R]
  ring

end

end SigmaModel.ConditionalInverse
