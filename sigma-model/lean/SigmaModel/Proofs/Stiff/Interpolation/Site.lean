module

public import SigmaModel.Proofs.Stiff.Interpolation.Radial

/-!
# ConditionalInterpolation: the site terms
The half squared chord of P2:L2476–2479 and a convex increasing profile of it:
convexity, the radial pairing of P2:L2552–2557 and the Hessian bound.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open Set Filter
open SigmaModel.Compact SigmaModel.Stiff
open scoped Topology RealInnerProductSpace

variable {χ : PassProfile (1/4) (1/2)} {d : ℕ} {v : Amb d}

/-- The radial chord as a function of the site variable. -/
@[expose] noncomputable def chordFn (χ : PassProfile (1/4) (1/2)) (v u : Amb d) : ℝ :=
  1 - Real.sqrt (1 - ‖v‖^2) + Real.sqrt (1 - ‖v‖^2) * radial χ u - ⟪v, u⟫

theorem radialChord_eq (u v : Amb d) : radialChord χ u v = chordFn χ v u := by
  simp only [radialChord, chordFn, radial, radialG_eq_profile (norm_nonneg u)]

private theorem height_bounds (hv : ‖v‖ ≤ 1/8) :
    3/4 ≤ Real.sqrt (1 - ‖v‖^2) ∧ Real.sqrt (1 - ‖v‖^2) ≤ 1 := by
  have h2 : ‖v‖^2 ≤ 1/64 := by nlinarith [norm_nonneg v]
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg ‖v‖])

theorem chord_polyJets : PolyJets (chordFn χ v) := by
  have h := polyJets_add (polyJets_add
    (polyJets_const (E := Amb d) (1 - Real.sqrt (1 - ‖v‖^2)))
    (polyJets_const_mul (radial_polyJets (χ := χ)) (Real.sqrt (1 - ‖v‖^2))))
    (polyJets_clm (-(innerSL ℝ v)))
  exact h

private theorem chord_smooth_two : ContDiff ℝ 2 (chordFn χ v) :=
  chord_polyJets.1.of_le (WithTop.coe_le_coe.mpr le_top)

private theorem radial_two : ContDiff ℝ 2 (radial χ : Amb d → ℝ) :=
  radial_smooth.of_le (WithTop.coe_le_coe.mpr le_top)

theorem chord_convex : ConvexOn ℝ univ (chordFn χ v) := by
  have h1 : ConvexOn ℝ univ (fun u : Amb d => Real.sqrt (1 - ‖v‖^2) * radial χ u) :=
    radial_convex.smul (Real.sqrt_nonneg _)
  have h2 : ConvexOn ℝ univ (fun u : Amb d => (-(innerSL ℝ v)) u) :=
    (-(innerSL ℝ v)).toLinearMap.convexOn convex_univ
  exact ((convexOn_const (1 - Real.sqrt (1 - ‖v‖^2)) convex_univ).add h1).add h2

theorem chord_at_centre (hv : ‖v‖ ≤ 1/8) : chordFn χ v v = 0 := by
  have hn : |‖v‖| ≤ 1/4 := by rw [abs_norm]; linarith
  have h2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hr : radial χ v = 1 - Real.sqrt (1 - ‖v‖^2) := by
    have h : radial χ v = radialG χ ‖v‖ := (radialG_eq_profile (norm_nonneg v)).symm
    have h' := radial_lower (χ := χ) v
    rw [h]
    have hc : χ.f ‖v‖ = 1 := χ.one _ (by linarith)
    have hl : radial χ =ᶠ[𝓝 v] fun w => 1 - Real.sqrt (1 - ‖w‖^2) := by
      have hsmall : ‖v‖ < 1/4 := by linarith
      have hsq : 1 - ‖v‖^2 ≠ 0 := by nlinarith [norm_nonneg v]
      exact radial_local_of_lt hsmall
    rw [← h]
    exact hl.eq_of_nhds
  have hs : Real.sqrt (1 - ‖v‖^2) ^ 2 = 1 - ‖v‖^2 := Real.sq_sqrt (by linarith)
  rw [chordFn, hr, real_inner_self_eq_norm_sq]
  linear_combination -hs

theorem chord_fderiv (u h : Amb d) :
    fderiv ℝ (chordFn χ v) u h =
      Real.sqrt (1 - ‖v‖^2) * fderiv ℝ (radial χ) u h - ⟪v, h⟫ := by
  have hr : Differentiable ℝ (radial χ : Amb d → ℝ) := radial_two.differentiable (by simp)
  have hf : HasFDerivAt (chordFn χ v)
      (Real.sqrt (1 - ‖v‖^2) • fderiv ℝ (radial χ) u - innerSL ℝ v) u :=
    (((hr u).hasFDerivAt.const_mul _).const_add _).sub (innerSL ℝ v).hasFDerivAt
  rw [hf.fderiv]
  rfl

theorem chord_fderiv_le (hv : ‖v‖ ≤ 1/8) (u h : Amb d) :
    |fderiv ℝ (chordFn χ v) u h| ≤ (2 * ‖u‖ + ‖v‖) * ‖h‖ := by
  rw [chord_fderiv]
  have ha := height_bounds hv
  refine (abs_sub _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (abs_real_inner_le_norm _ _)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul ha.2 (radial_fderiv_le u h) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem chord_fderiv_centre (hv : ‖v‖ ≤ 1/8) (h : Amb d) :
    fderiv ℝ (chordFn χ v) v h = 0 := by
  have ha := height_bounds hv
  have h0 : Real.sqrt (1 - ‖v‖^2) ≠ 0 := by linarith [ha.1]
  rw [chord_fderiv, radial_fderiv_small (by linarith), mul_div_cancel₀ _ h0, sub_self]

private theorem chord_line (u h : Amb d) :
    deriv (deriv (fun t : ℝ => chordFn χ v (u + t • h))) 0 =
      Real.sqrt (1 - ‖v‖^2) * fderiv ℝ (fderiv ℝ (radial χ)) u h h := by
  have hr : Differentiable ℝ (radial χ : Amb d → ℝ) := radial_two.differentiable (by simp)
  rw [line_deriv (chord_smooth_two.differentiable (by simp))]
  simp only [chord_fderiv]
  have h1 := line_hasDerivAt_two (radial_two (χ := χ) (d := d)) u h 0
  rw [zero_smul, add_zero] at h1
  exact ((h1.const_mul _).sub_const _).deriv

theorem chord_bounded (hv : ‖v‖ ≤ 1/8) {u : Amb d} {S : ℝ} (hS : 0 ≤ S)
    (hu : chordFn χ v u ≤ S) : ‖u‖ ≤ 2 + 2 * S := by
  have ha := height_bounds hv
  have h1 := radial_lower (χ := χ) u
  have h2 : ⟪v, u⟫ ≤ 1/8 * ‖u‖ :=
    (real_inner_le_norm v u).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have h3 : 3/4 * (‖u‖^2 / 2) ≤ Real.sqrt (1 - ‖v‖^2) * radial χ u :=
    mul_le_mul ha.1 h1 (by positivity) (Real.sqrt_nonneg _)
  unfold chordFn at hu
  by_contra hc
  have hu2 : 2 ≤ ‖u‖ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hu2 (norm_nonneg u)]

/-- A second primitive of a hump evaluated at the radial chord. -/
@[expose] noncomputable def siteFn (η : ℝ → ℝ) (χ : PassProfile (1/4) (1/2)) (v u : Amb d) : ℝ :=
  ramp η (chordFn χ v u)

variable {η : ℝ → ℝ} {c S : ℝ}

theorem site_polyJets (hη : Hump η c S) : PolyJets (siteFn η χ v) := by
  have h : PolyJets (fun u => ramp η (chordFn χ v u)) :=
    polyJets_comp hη.polyJets chord_polyJets
  exact h

private theorem site_smooth_two (hη : Hump η c S) : ContDiff ℝ 2 (siteFn η χ v) :=
  (site_polyJets hη).1.of_le (WithTop.coe_le_coe.mpr le_top)

theorem site_nonneg (hη : Hump η c S) (u : Amb d) : 0 ≤ siteFn η χ v u := hη.ramp_nonneg _

theorem site_convex (hη : Hump η c S) : ConvexOn ℝ univ (siteFn η χ v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := (chord_convex (χ := χ) (v := v)).2 (mem_univ x) (mem_univ y) ha hb hab
  exact (hη.monotone_ramp h).trans
    (hη.convex_ramp.2 (mem_univ _) (mem_univ _) ha hb hab)

theorem site_fderiv (hη : Hump η c S) (u h : Amb d) :
    fderiv ℝ (siteFn η χ v) u h =
      slope η (chordFn χ v u) * fderiv ℝ (chordFn χ v) u h := by
  have hr : Differentiable ℝ (chordFn χ v) := chord_smooth_two.differentiable (by simp)
  have hf : HasFDerivAt (siteFn η χ v)
      (slope η (chordFn χ v u) • fderiv ℝ (chordFn χ v) u) u :=
    (ramp_hasDerivAt hη.smooth.continuous _).comp_hasFDerivAt u (hr u).hasFDerivAt
  rw [hf.fderiv]
  rfl

/-- The radial pairing dominates the site term. -/
theorem site_le_pairing (hη : Hump η c S) (hv : ‖v‖ ≤ 1/8) (u : Amb d) :
    siteFn η χ v u ≤ fderiv ℝ (siteFn η χ v) u (u - v) := by
  have hr : Differentiable ℝ (chordFn χ v) := chord_smooth_two.differentiable (by simp)
  have h := convex_gradient hr chord_convex u v
  rw [chord_at_centre hv] at h
  have h' : chordFn χ v u ≤ fderiv ℝ (chordFn χ v) u (u - v) := by
    rw [show v - u = -(u - v) by abel, map_neg] at h
    linarith
  rw [site_fderiv hη]
  exact (hη.ramp_le_mul _).trans (mul_le_mul_of_nonneg_left h' (hη.slope_nonneg _))

/-- On a set where the slope is bounded the pairing grows quadratically. -/
theorem site_pairing_le (hη : Hump η c S) (hv : ‖v‖ ≤ 1/8) {A : ℝ} {u : Amb d}
    (hA : slope η (chordFn χ v u) ≤ A) :
    |fderiv ℝ (siteFn η χ v) u (u - v)| ≤ 3 * A * (1 + ‖u - v‖^2) := by
  have h0 := hη.slope_nonneg (chordFn χ v u)
  have hA0 : 0 ≤ A := h0.trans hA
  have hu : ‖u‖ ≤ ‖u - v‖ + 1/8 := by
    have := norm_le_norm_sub_add u v
    linarith
  have hb : (2 * ‖u‖ + ‖v‖) * ‖u - v‖ ≤ 3 * (1 + ‖u - v‖^2) := by
    have h1 : 2 * ‖u‖ + ‖v‖ ≤ 2 * ‖u - v‖ + 1 := by linarith
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    nlinarith [sq_nonneg (‖u - v‖ - 1)]
  rw [site_fderiv hη, abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul hA ((chord_fderiv_le hv u (u - v)).trans hb) (abs_nonneg _) hA0).trans_eq ?_
  ring

theorem site_fderiv_centre (hη : Hump η c S) (hv : ‖v‖ ≤ 1/8) (h : Amb d) :
    fderiv ℝ (siteFn η χ v) v h = 0 := by
  rw [site_fderiv hη, chord_fderiv_centre hv, mul_zero]

private theorem site_line (hη : Hump η c S) (u h : Amb d) :
    fderiv ℝ (fderiv ℝ (siteFn η χ v)) u h h =
      η (chordFn χ v u) * (fderiv ℝ (chordFn χ v) u h)^2 +
        slope η (chordFn χ v u) *
          (Real.sqrt (1 - ‖v‖^2) * fderiv ℝ (fderiv ℝ (radial χ)) u h h) := by
  have hr : ContDiff ℝ 2 (chordFn χ v) := chord_smooth_two
  have hrd : Differentiable ℝ (chordFn χ v) := hr.differentiable (by simp)
  have hR1 := line_hasDerivAt hrd u h
  have hR2 := line_hasDerivAt_two hr u h 0
  have h2 : fderiv ℝ (fderiv ℝ (chordFn χ v)) u h h =
      Real.sqrt (1 - ‖v‖^2) * fderiv ℝ (fderiv ℝ (radial χ)) u h h := by
    rw [← line_second hr, chord_line]
  have h1 : deriv (fun t : ℝ => siteFn η χ v (u + t • h)) =
      fun t => slope η (chordFn χ v (u + t • h)) * fderiv ℝ (chordFn χ v) (u + t • h) h :=
    funext fun t => ((ramp_hasDerivAt hη.smooth.continuous _).comp t (hR1 t)).deriv
  have h3 := ((slope_hasDerivAt hη.smooth.continuous _).comp 0 (hR1 0)).mul hR2
  rw [← line_second (site_smooth_two hη), h1]
  refine h3.deriv.trans ?_
  simp only [Function.comp_apply, zero_smul, add_zero, h2]
  ring

theorem site_second_nonneg (hη : Hump η c S) (u h : Amb d) :
    0 ≤ fderiv ℝ (fderiv ℝ (siteFn η χ v)) u h h :=
  second_nonneg (site_smooth_two hη) (site_convex hη) u h

/-- The Hessian of a site term is bounded, uniformly in the centre. -/
theorem site_second_bound (hη : Hump η c S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Amb d, ‖v‖ ≤ 1/8 → ∀ u h k : Amb d,
      |fderiv ℝ (fderiv ℝ (siteFn η χ v)) u h k| ≤ M * ‖h‖ * ‖k‖ := by
  have hsupp : HasCompactSupport η := by
    refine HasCompactSupport.intro (isCompact_Icc (a := c) (b := S)) fun r hr => ?_
    rcases lt_or_ge r c with h1 | h1
    · exact hη.low r h1
    · exact hη.high r (lt_of_not_ge fun h2 => hr ⟨h1, h2⟩)
  obtain ⟨N, hN⟩ := hsupp.exists_bound_of_continuous hη.smooth.continuous
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  let T := 2 + 2 * |S|
  let D := 2 * T + 1/8
  refine ⟨N * D^2 + slope η S * 2, ?_, fun v hv u h k => ?_⟩
  · have := hη.slope_nonneg S
    positivity
  have hM0 : 0 ≤ N * D^2 + slope η S * 2 := by
    have := hη.slope_nonneg S
    positivity
  have hs := site_smooth_two (χ := χ) (v := v) hη
  refine form_bound _ (second_symm hs u) (site_second_nonneg hη u) (fun w => ?_) hM0 h k
  have ha := height_bounds hv
  have hrad := radial_second (χ := χ) u w
  rw [site_line hη, add_mul]
  refine add_le_add ?_ ?_
  · rcases le_or_gt (chordFn χ v u) S with hr | hr
    swap
    · rw [hη.high _ hr, zero_mul]
      positivity
    have hu : ‖u‖ ≤ T := by
      exact chord_bounded hv (abs_nonneg S) (hr.trans (le_abs_self _))
    have hder : |fderiv ℝ (chordFn χ v) u w| ≤ D * ‖w‖ := by
      refine (chord_fderiv_le hv u w).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      dsimp only [D]
      linarith
    have hsq : (fderiv ℝ (chordFn χ v) u w)^2 ≤ (D * ‖w‖)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hder 2
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul ((le_abs_self _).trans (hN _)) hsq (sq_nonneg _) hN0
  · rw [mul_assoc]
    refine mul_le_mul (hη.slope_le _) ?_ (mul_nonneg (Real.sqrt_nonneg _) hrad.1)
      (hη.slope_nonneg _)
    exact (mul_le_mul ha.2 hrad.2 hrad.1 zero_le_one).trans_eq (one_mul _)

end SigmaModel.ConditionalInterpolation
