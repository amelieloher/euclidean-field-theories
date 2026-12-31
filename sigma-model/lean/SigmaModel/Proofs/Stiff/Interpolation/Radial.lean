module

public import SigmaModel.Proofs.Stiff.Interpolation.Ramp
public import SigmaModel.Proofs.Stiff.Interpolation.Lines
public import SigmaModel.Defs.Stiff.Potential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# ConditionalInterpolation: the radial extension
The function of P2:L2479 as a function of the site variable: smooth, convex,
with Hessian between zero and two and polynomially bounded jets.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open MeasureTheory intervalIntegral Set Filter
open SigmaModel.Compact SigmaModel.Stiff
open scoped Topology RealInnerProductSpace

/-- The excess of the radial second derivative over one. -/
@[expose] noncomputable def bend (χ : PassProfile (1/4) (1/2)) (t : ℝ) : ℝ :=
  χ.f |t| * ((1 - t^2) ^ (-(3/2 : ℝ)) - 1)

/-- The radial extension, as a function on the whole line. -/
@[expose] noncomputable def radialProfile (χ : PassProfile (1/4) (1/2)) : ℝ → ℝ :=
  ramp (fun t => 1 + bend χ t)

variable {χ : PassProfile (1/4) (1/2)} {d : ℕ}

private theorem bend_far (t : ℝ) (ht : 1/2 ≤ |t|) : bend χ t = 0 := by
  rw [bend, χ.zero _ ht, zero_mul]

private theorem bend_smooth : ContDiff ℝ (⊤ : ℕ∞) (bend χ) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  rcases lt_or_ge |t| (3/4) with ht | ht
  swap
  · have h : bend χ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(continuous_abs.tendsto t).eventually
        (lt_mem_nhds (show 1/2 < |t| by linarith))] with s hs
      exact bend_far s hs.le
    exact contDiffAt_const.congr_of_eventuallyEq h
  have hcut : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => χ.f |s|) t := by
    rcases eq_or_ne t 0 with rfl | h0
    · have h : (fun s => χ.f |s|) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
        filter_upwards [(continuous_abs.tendsto (0 : ℝ)).eventually
          (gt_mem_nhds (show |(0 : ℝ)| < 1/4 by norm_num))] with s hs
        exact χ.one _ hs.le
      exact contDiffAt_const.congr_of_eventuallyEq h
    · exact χ.smooth.contDiffAt.comp t (contDiffAt_abs h0)
  have hpos : 0 < 1 - t^2 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  exact hcut.mul (((contDiffAt_const.sub (contDiffAt_id.pow 2)).rpow_const_of_ne
    hpos.ne').sub contDiffAt_const)

private theorem bend_bounds (t : ℝ) : 0 ≤ bend χ t ∧ bend χ t ≤ 1 := by
  rcases le_or_gt (1/2) |t| with ht | ht
  · rw [bend_far t ht]
    norm_num
  have hsq : t^2 ≤ 1/4 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have hx : 0 < 1 - t^2 := by linarith
  have hx1 : 1 - t^2 ≤ 1 := by linarith [sq_nonneg t]
  have h1 : 1 ≤ (1 - t^2) ^ (-(3/2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by norm_num)
  have h2 : (1 - t^2) ^ (-(3/2 : ℝ)) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_ge hx hx1
      (show (-2 : ℝ) ≤ -(3/2) by norm_num)).trans ?_
    rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    push_cast
    nlinarith
  have hc := χ.bounds |t|
  exact ⟨mul_nonneg hc.1 (by linarith),
    (mul_le_mul hc.2 (show (1 - t^2) ^ (-(3/2 : ℝ)) - 1 ≤ 1 by linarith) (by linarith)
      zero_le_one).trans_eq (one_mul 1)⟩

private theorem second_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t => 1 + bend χ t) :=
  contDiff_const.add bend_smooth

private theorem radial_smooth_line : ContDiff ℝ (⊤ : ℕ∞) (radialProfile χ) :=
  ramp_smooth second_smooth

theorem radialG_eq_profile {r : ℝ} (hr : 0 ≤ r) : radialG χ r = radialProfile χ r := by
  unfold radialG radialProfile ramp
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hr] at ht
  change (r - t) * _ = (r - t) * (1 + bend χ t)
  rw [bend, abs_of_nonneg ht.1]
  ring

/-- Near the origin the profile is the height of the sphere. -/
private theorem profile_small {r : ℝ} (hr : |r| ≤ 1/4) :
    radialProfile χ r = 1 - Real.sqrt (1 - r^2) := by
  have hmem : ∀ s ∈ uIcc 0 r, |s| ≤ 1/4 ∧ 0 < 1 - s^2 := by
    intro s hs
    have h : |s| ≤ |r| := by
      have := abs_sub_left_of_mem_uIcc hs
      simpa using this
    have h' := h.trans hr
    refine ⟨h', ?_⟩
    have := sq_abs s
    nlinarith [abs_nonneg s]
  have hd : ∀ s : ℝ, 0 < 1 - s^2 →
      HasDerivAt (fun x => Real.sqrt (1 - x^2)) (-s / Real.sqrt (1 - s^2)) s := by
    intro s hs
    have h := (((hasDerivAt_id s).pow 2).const_sub 1).sqrt hs.ne'
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, id_eq]
    push_cast
    ring
  refine ramp_eq_of_derivs (f := fun s => 1 - Real.sqrt (1 - s^2))
    (f' := fun s => s / Real.sqrt (1 - s^2)) (fun s hs => ?_)
    (fun s hs => ?_) second_smooth.continuous.continuousOn (by simp) (by simp)
  · refine ((hd s (hmem s hs).2).const_sub 1).congr_deriv ?_
    ring
  · obtain ⟨hs1, hs2⟩ := hmem s hs
    have hq : 0 < Real.sqrt (1 - s^2) := Real.sqrt_pos.mpr hs2
    have h := (hasDerivAt_id s).div (hd s hs2) hq.ne'
    refine h.congr_deriv ?_
    have hrpow : (1 - s^2) ^ (-(3/2 : ℝ)) = (Real.sqrt (1 - s^2) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hs2.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs2.le]
      norm_num
    have hsq : Real.sqrt (1 - s^2) ^ 2 = 1 - s^2 := Real.sq_sqrt hs2.le
    rw [bend, χ.one _ hs1, hrpow]
    simp only [id_eq]
    field_simp
    rw [hsq]
    ring

private theorem slope_bounds {r : ℝ} (hr : 0 ≤ r) :
    r ≤ slope (fun t => 1 + bend χ t) r ∧ slope (fun t => 1 + bend χ t) r ≤ 2 * r := by
  have hi := (second_smooth (χ := χ)).continuous.intervalIntegrable (μ := volume) 0 r
  unfold slope
  constructor
  · have h := integral_mono_on hr intervalIntegrable_const hi
      (fun t _ => le_add_of_nonneg_right (bend_bounds (χ := χ) t).1)
    simpa using h
  · have h := integral_mono_on (g := fun _ => (2 : ℝ)) hr hi intervalIntegrable_const
      (fun t _ => by linarith [(bend_bounds (χ := χ) t).2])
    simpa [mul_comm] using h

private theorem profile_split (r : ℝ) :
    radialProfile χ r = r^2 / 2 + ramp (bend χ) r := by
  have hb : Continuous (bend χ) := bend_smooth.continuous
  have h1 : ramp (fun _ => (1 : ℝ)) r = r^2 / 2 :=
    ramp_eq_of_derivs (f := fun s => s^2/2) (f' := fun s => s)
      (fun s _ => (((hasDerivAt_id s).pow 2).div_const 2).congr_deriv (by simp))
      (fun s _ => hasDerivAt_id s) continuousOn_const (by simp) rfl
  rw [← h1]
  unfold radialProfile ramp
  rw [← intervalIntegral.integral_add]
  · simp only [mul_add]
  · exact ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
  · exact ((continuous_const.sub continuous_id).mul hb).intervalIntegrable _ _

/-- A second primitive of a nonnegative function of the norm is convex. -/
private theorem ramp_norm_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ζ : ℝ → ℝ} (hζ : Continuous ζ) (h0 : ∀ t, 0 ≤ ζ t) :
    ConvexOn ℝ univ (fun u : E => ramp ζ ‖u‖) := by
  have hd : Differentiable ℝ (ramp ζ) := fun s => (ramp_hasDerivAt hζ s).differentiableAt
  have hsm : Monotone (slope ζ) :=
    monotone_of_deriv_nonneg (fun s => (slope_hasDerivAt hζ s).differentiableAt)
      fun s => by rw [deriv_slope hζ]; exact h0 s
  have hc : ConvexOn ℝ univ (ramp ζ) :=
    Monotone.convexOn_univ_of_deriv hd (by rw [deriv_ramp hζ]; exact hsm)
  have hm : MonotoneOn (ramp ζ) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
      hd.differentiableOn fun s hs => ?_
    rw [interior_Ici] at hs
    rw [deriv_ramp hζ]
    exact integral_nonneg (le_of_lt hs) fun t _ => h0 t
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hn : ‖a • x + b • y‖ ≤ a • ‖x‖ + b • ‖y‖ :=
    (convexOn_norm convex_univ).2 (mem_univ x) (mem_univ y) ha hb hab
  exact (hm (mem_Ici.mpr (norm_nonneg _))
    (mem_Ici.mpr ((norm_nonneg _).trans hn)) hn).trans
    (hc.2 (mem_univ _) (mem_univ _) ha hb hab)

/-- The radial extension of the site variable. -/
@[expose] noncomputable def radial (χ : PassProfile (1/4) (1/2)) (u : Amb d) : ℝ :=
  radialProfile χ ‖u‖

theorem radial_local_of_lt {u : Amb d} (hu : ‖u‖ < 1/4) :
    radial χ =ᶠ[𝓝 u] fun w => 1 - Real.sqrt (1 - ‖w‖^2) := by
  filter_upwards [(continuous_norm.tendsto u).eventually (gt_mem_nhds hu)] with w hw
  exact profile_small (by rw [abs_norm]; exact hw.le)

theorem radial_smooth : ContDiff ℝ (⊤ : ℕ∞) (radial χ : Amb d → ℝ) := by
  refine contDiff_iff_contDiffAt.mpr fun u => ?_
  rcases lt_or_ge ‖u‖ (1/4) with hu | hu
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (radial_local_of_lt hu)
    have hpos : 1 - ‖u‖^2 ≠ 0 := by nlinarith [norm_nonneg u]
    exact contDiffAt_const.sub
      ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hpos)
  · have h0 : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu)
    exact radial_smooth_line.contDiffAt.comp u (contDiffAt_norm ℝ h0)

theorem radial_convex : ConvexOn ℝ univ (radial χ : Amb d → ℝ) :=
  ramp_norm_convex (second_smooth (χ := χ)).continuous
    fun t => add_nonneg zero_le_one (bend_bounds t).1

theorem radial_lower (u : Amb d) : ‖u‖^2 / 2 ≤ radial χ u := by
  rw [radial, profile_split]
  refine le_add_of_nonneg_right (integral_nonneg (norm_nonneg u) fun t ht => ?_)
  exact mul_nonneg (by linarith [ht.2]) (bend_bounds t).1

theorem radial_fderiv_le (u h : Amb d) :
    |fderiv ℝ (radial χ) u h| ≤ 2 * ‖u‖ * ‖h‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hmin : IsLocalMin (radial χ : Amb d → ℝ) 0 := by
      refine Eventually.of_forall fun w => ?_
      have h0 : radial χ (0 : Amb d) = 0 := by
        simp [radial, radialProfile, ramp]
      rw [h0]
      exact (by positivity : (0 : ℝ) ≤ ‖w‖^2/2).trans (radial_lower w)
    simp [hmin.fderiv_eq_zero]
  have hn : DifferentiableAt ℝ (fun w : Amb d => ‖w‖) u :=
    (contDiffAt_norm ℝ hu (n := 1)).differentiableAt (by simp)
  have hp := ramp_hasDerivAt (second_smooth (χ := χ)).continuous ‖u‖
  have hf : HasFDerivAt (radial χ : Amb d → ℝ)
      (slope (fun t => 1 + bend χ t) ‖u‖ • fderiv ℝ (fun w : Amb d => ‖w‖) u) u :=
    hp.comp_hasFDerivAt u hn.hasFDerivAt
  have hs := slope_bounds (χ := χ) (norm_nonneg u)
  have h1 : ‖fderiv ℝ (fun w : Amb d => ‖w‖) u‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := u)
      (lipschitzWith_one_norm (E := Amb d))
  have h2 : |fderiv ℝ (fun w : Amb d => ‖w‖) u h| ≤ ‖h‖ := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fun w : Amb d => ‖w‖) u).le_opNorm h).trans ?_
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)
  rw [hf.fderiv, smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg ((norm_nonneg u).trans hs.1)]
  exact mul_le_mul hs.2 h2 (abs_nonneg _) (by positivity)

theorem radial_fderiv_small {v : Amb d} (hv : ‖v‖ < 1/4) (h : Amb d) :
    fderiv ℝ (radial χ) v h = ⟪v, h⟫ / Real.sqrt (1 - ‖v‖^2) := by
  have hpos : 0 < 1 - ‖v‖^2 := by nlinarith [norm_nonneg v]
  have h1 := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_sub 1).sqrt hpos.ne').const_sub 1
  rw [(radial_local_of_lt hv).fderiv_eq, h1.fderiv]
  simp only [neg_apply, smul_apply, coe_innerSL_apply, smul_eq_mul, two_smul, add_apply, smul_neg]
  field_simp
  ring

theorem radial_second (u h : Amb d) :
    0 ≤ fderiv ℝ (fderiv ℝ (radial χ)) u h h ∧
      fderiv ℝ (fderiv ℝ (radial χ)) u h h ≤ 2 * ‖h‖^2 := by
  have hs : ContDiff ℝ 2 (radial χ : Amb d → ℝ) :=
    radial_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨second_nonneg hs radial_convex u h, ?_⟩
  let q : Amb d → ℝ := fun w => ‖w‖^2 - radial χ w
  have hq : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).sub hs
  have hqc : ConvexOn ℝ univ q := by
    have he : q = fun w : Amb d => ramp (fun t => 1 - bend χ t) ‖w‖ := by
      funext w
      have hb : Continuous (bend χ) := bend_smooth.continuous
      have hsum : ramp (fun t => 1 - bend χ t) ‖w‖ + radialProfile χ ‖w‖ = ‖w‖^2 := by
        have h2 : ramp (fun _ => (2 : ℝ)) ‖w‖ = ‖w‖^2 :=
          ramp_eq_of_derivs (f := fun s => s^2) (f' := fun s => 2 * s)
            (fun s _ => ((hasDerivAt_id s).pow 2).congr_deriv (by simp))
            (fun s _ => ((hasDerivAt_id s).const_mul 2).congr_deriv (by simp))
            continuousOn_const (by simp) (by simp)
        rw [← h2]
        unfold radialProfile ramp
        rw [← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun t _ => ?_
          ring
        · exact ((continuous_const.sub continuous_id).mul
            (continuous_const.sub hb)).intervalIntegrable _ _
        · exact ((continuous_const.sub continuous_id).mul
            (continuous_const.add hb)).intervalIntegrable _ _
      change ‖w‖^2 - radialProfile χ ‖w‖ = _
      linarith
    rw [he]
    exact ramp_norm_convex (continuous_const.sub bend_smooth.continuous)
      fun t => sub_nonneg.mpr (bend_bounds t).2
  have h0 := second_nonneg hq hqc u h
  rw [← line_second hq] at h0
  rw [← line_second hs]
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u + t • h) h t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const h).const_add u
  have hsd : Differentiable ℝ (radial χ : Amb d → ℝ) := hs.differentiable (by simp)
  have hn1 : deriv (fun t : ℝ => ‖u + t • h‖^2) = fun t => 2 * ⟪u + t • h, h⟫ :=
    funext fun t => (hl t).norm_sq.deriv
  have hn2 : HasDerivAt (fun t : ℝ => 2 * ⟪u + t • h, h⟫) (2 * ‖h‖^2) 0 := by
    have h1 := ((hl 0).inner ℝ (hasDerivAt_const (0 : ℝ) h)).const_mul 2
    simpa [real_inner_self_eq_norm_sq] using h1
  have hr1 := line_deriv hsd u h
  have hr2 := line_hasDerivAt_two hs u h 0
  have hq1 : deriv (fun t : ℝ => q (u + t • h)) =
      fun t => 2 * ⟪u + t • h, h⟫ - fderiv ℝ (radial χ) (u + t • h) h := by
    funext t
    exact (((hl t).norm_sq).sub (line_hasDerivAt hsd u h t)).deriv
  rw [hq1] at h0
  have h3 := (hn2.sub hr2).deriv
  change deriv (fun t : ℝ => 2 * ⟪u + t • h, h⟫ - fderiv ℝ (radial χ) (u + t • h) h) 0 = _
    at h3
  rw [h3] at h0
  rw [hr1, hr2.deriv]
  linarith

/-- The norm is homogeneous, so its derivatives are bounded away from the origin. -/
private theorem norm_jets_far (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Amb d, 1 ≤ ‖u‖ →
      ‖iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖) u‖ ≤ C * (1 + ‖u‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_le_one, fun u _ => by simp⟩
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Amb d => ‖w‖) {0}ᶜ :=
    fun w hw => (contDiffAt_norm ℝ hw).contDiffWithinAt
  have ho : IsOpen ({0}ᶜ : Set (Amb d)) := isOpen_compl_singleton
  have hsub : Metric.sphere (0 : Amb d) 1 ⊆ {0}ᶜ := by
    intro w hw h0
    rw [mem_singleton_iff] at h0
    simp [h0] at hw
  have hcont : ContinuousOn (iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖))
      (Metric.sphere 0 1) := by
    refine ContinuousOn.mono (fun w hw => ?_) hsub
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Amb d => ‖w‖) w :=
      hsm.contDiffAt (ho.mem_nhds hw)
    exact ((h.of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv
      (le_refl (n : WithTop ℕ∞))).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Amb d) 1).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
  set t := ‖u‖ with ht
  have ht0 : 0 < t := zero_lt_one.trans_le hu
  let w : Amb d := t⁻¹ • u
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, ← ht, abs_of_pos ht0, ht0.ne']
  have htw : t • w = u := by simp [w, smul_smul, ht0.ne']
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  let L : Amb d ≃L[ℝ] Amb d := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht0.ne')
  have hL : ∀ z, L z = t • z := fun z => rfl
  have hpre : L ⁻¹' ({0}ᶜ) = {0}ᶜ := by
    ext z
    simp [hL, ht0.ne']
  have h := L.iteratedFDerivWithin_comp_right (fun w : Amb d => ‖w‖) ho.uniqueDiffOn
    (x := w) (show L w ∈ ({0}ᶜ : Set (Amb d)) by rw [hL, htw]; exact norm_pos_iff.mp ht0) n
  rw [hpre, iteratedFDerivWithin_of_isOpen n ho (show w ∈ ({0}ᶜ : Set (Amb d)) from hw0),
    iteratedFDerivWithin_of_isOpen n ho
      (show L w ∈ ({0}ᶜ : Set (Amb d)) by rw [hL, htw]; exact norm_pos_iff.mp ht0),
    hL, htw] at h
  have hcomp : ((fun w : Amb d => ‖w‖) ∘ L) = t • fun w : Amb d => ‖w‖ := by
    funext z
    simp [hL, norm_smul, abs_of_pos ht0]
  have hat : ContDiffAt ℝ (n : WithTop ℕ∞) (fun w : Amb d => ‖w‖) w :=
    contDiffAt_norm ℝ hw0
  rw [hcomp, iteratedFDeriv_const_smul_apply hat] at h
  have happ : t * ‖iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖) w‖ =
      ‖(iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖) u).compContinuousLinearMap
        (fun _ => (L : Amb d →L[ℝ] Amb d))‖ := by
    rw [← h, norm_smul, Real.norm_of_nonneg ht0.le]
  have heq : (iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖) u).compContinuousLinearMap
      (fun _ => (L : Amb d →L[ℝ] Amb d)) =
        (t^n) • iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖) u := by
    ext m
    change iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖) u (fun i => t • m i) = _
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)] at happ
  have hle : ‖iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖) u‖ ≤
      ‖iteratedFDeriv ℝ n (fun w : Amb d => ‖w‖) w‖ := by
    refine le_of_mul_le_mul_left ?_ ht0
    rw [happ]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact le_self_pow₀ hu hn.ne'
  refine hle.trans ((hC w (by simpa using hw)).trans ?_)
  refine (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right _ _) ?_)
  linarith

theorem radial_polyJets : PolyJets (radial χ : Amb d → ℝ) := by
  refine ⟨radial_smooth, fun n => ?_⟩
  have hb : Continuous (bend χ) := bend_smooth.continuous
  let α := slope (bend χ) (1/2)
  let β := ∫ t in (0 : ℝ)..(1/2), t * bend χ t
  have hfar : ∀ r : ℝ, 1/2 ≤ r → radialProfile χ r = r^2/2 + (α * r - β) := by
    intro r hr
    rw [profile_split, ramp_eq hb]
    have h1 : slope (bend χ) r = α := by
      have h : slope (bend χ) r - α = ∫ t in (1/2 : ℝ)..r, bend χ t :=
        integral_interval_sub_left (hb.intervalIntegrable _ _) (hb.intervalIntegrable _ _)
      have h0 : ∫ t in (1/2 : ℝ)..r, bend χ t = 0 := by
        refine integral_zero_ae (Eventually.of_forall fun t ht => ?_)
        rw [uIoc_of_le hr] at ht
        exact bend_far t (ht.1.le.trans (le_abs_self t))
      linarith
    have h2 : (∫ t in (0 : ℝ)..r, t * bend χ t) = β := by
      have hc : Continuous (fun t => t * bend χ t) := continuous_id.mul hb
      have h : (∫ t in (0 : ℝ)..r, t * bend χ t) - β = ∫ t in (1/2 : ℝ)..r, t * bend χ t :=
        integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      have h0 : ∫ t in (1/2 : ℝ)..r, t * bend χ t = 0 := by
        refine integral_zero_ae (Eventually.of_forall fun t ht => ?_)
        rw [uIoc_of_le hr] at ht
        rw [bend_far t (ht.1.le.trans (le_abs_self t)), mul_zero]
      linarith
    rw [h1, h2, mul_comm r α]
  let N : Amb d → ℝ := fun w => ‖w‖
  let P : Amb d → ℝ := fun w => (1/2) * ⟪w, w⟫ - β
  have hP : PolyJets P := by
    have h1 : PolyJets (fun w : Amb d => ⟪w, w⟫) :=
      polyJets_bilinear (innerSL ℝ) (polyJets_clm (ContinuousLinearMap.id ℝ _))
        (polyJets_clm (ContinuousLinearMap.id ℝ _))
    have h2 := polyJets_add (polyJets_const_mul h1 (1/2)) (polyJets_const (E := Amb d) (-β))
    simpa only [P, sub_eq_add_neg] using h2
  obtain ⟨A, k, hA, hPb⟩ := hP.2 n
  obtain ⟨B, hB, hNb⟩ := norm_jets_far (d := d) n
  have hs : ContDiff ℝ (⊤ : ℕ∞) (radial χ : Amb d → ℝ) := radial_smooth
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Amb d) 1).exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨max C 0 + A + |α| * B, k + 1, by positivity, fun u => ?_⟩
  have h1 : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1k : 1 ≤ (1 + ‖u‖)^(k+1) := one_le_pow₀ h1
  rcases le_or_gt ‖u‖ 1 with hu | hu
  · refine (hC u (by simpa using hu)).trans ((le_max_left C 0).trans ?_)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1k)
    have : 0 ≤ |α| * B := by positivity
    linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hev : radial χ =ᶠ[𝓝 u] fun w => P w + α • N w := by
    filter_upwards [(continuous_norm.tendsto u).eventually
      (lt_mem_nhds (show 1/2 < ‖u‖ by linarith))] with w hw
    change radialProfile χ ‖w‖ = (1/2) * ⟪w, w⟫ - β + α * ‖w‖
    rw [hfar _ hw.le, real_inner_self_eq_norm_sq]
    ring
  have hNat : ContDiffAt ℝ (n : WithTop ℕ∞) N u := contDiffAt_norm ℝ hu0
  have hPat : ContDiffAt ℝ (n : WithTop ℕ∞) P u :=
    (hP.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds,
    fun_iteratedFDeriv_add_apply hPat (g := fun w => α • N w) (hNat.const_smul α),
    show (fun w => α • N w) = α • N from rfl, iteratedFDeriv_const_smul_apply hNat]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖iteratedFDeriv ℝ n P u‖ ≤ A * (1 + ‖u‖)^(k+1) :=
    (hPb u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_succ _)) hA)
  have h3 : ‖iteratedFDeriv ℝ n N u‖ ≤ B * (1 + ‖u‖)^(k+1) :=
    (hNb u hu.le).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ h1 (Nat.succ_ne_zero _)) hB)
  refine (add_le_add h2 (mul_le_mul_of_nonneg_left h3 (abs_nonneg α))).trans ?_
  have : 0 ≤ max C 0 * (1 + ‖u‖)^(k+1) := by positivity
  nlinarith

end SigmaModel.ConditionalInterpolation
