module

public import SigmaModel.Proofs.Stiff.Convexity.Primitives
public import SigmaModel.Proofs.Stiff.Convexity.Derivatives
public import SigmaModel.Defs.Stiff.Potential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The radial extension

P2:L2479–2480: the radial second derivative of `1 - √(1-|z|²)` is interpolated to one.
The extended function is smooth with temperate growth, convex, and its Hessian is bounded.
-/

public section

namespace SigmaModel.ConditionalConvexity

open MeasureTheory Set Filter intervalIntegral SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

variable (χ : PassProfile (1/4) (1/2))

/-- The part of the radial second derivative above one, extended evenly. -/
@[expose] noncomputable def radialKernel (t : ℝ) : ℝ :=
  χ.f |t| * ((1 - t ^ 2) ^ (-(3/2 : ℝ)) - 1)

/-- The smooth extension of `radialG` from the positive half line. -/
@[expose] noncomputable def radialSmooth (r : ℝ) : ℝ := r ^ 2 / 2 + twicePrim (radialKernel χ) r

theorem radialKernel_high {t : ℝ} (ht : 1/2 ≤ |t|) : radialKernel χ t = 0 := by
  rw [radialKernel, χ.zero _ ht, zero_mul]

theorem radialKernel_contDiff : ContDiff ℝ (⊤ : ℕ∞) (radialKernel χ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hp : ∀ s : ℝ, |s| < 1 →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (1 - t ^ 2) ^ (-(3/2 : ℝ)) - 1) s := by
    intro s hs
    have h1 : 1 - s ^ 2 ≠ 0 := by
      have := (sq_lt_one_iff_abs_lt_one s).mpr hs
      linarith
    exact ((contDiffAt_const.sub (contDiffAt_id.pow 2)).rpow_const_of_ne h1).sub contDiffAt_const
  by_cases h0 : |t| < 1/4
  · refine (hp t (h0.trans (by norm_num))).congr_of_eventuallyEq ?_
    have : ∀ᶠ s in 𝓝 t, |s| < 1/4 :=
      continuous_abs.continuousAt.eventually_lt_const h0
    filter_upwards [this] with s hs
    rw [radialKernel, χ.one _ hs.le, one_mul]
  by_cases h1 : |t| < 1
  · have ht : t ≠ 0 := by
      intro h
      apply h0
      rw [h, abs_zero]
      norm_num
    have ha : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => |s|) t := contDiffAt_norm ℝ ht
    exact (χ.smooth.contDiffAt.comp t ha).mul (hp t h1)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have : ∀ᶠ s in 𝓝 t, 1/2 < |s| :=
      continuous_abs.continuousAt.eventually_const_lt ((by norm_num : (1/2 : ℝ) < 1).trans_le
        (not_lt.mp h1))
    filter_upwards [this] with s hs
    exact radialKernel_high χ hs.le

theorem radialKernel_nonneg (t : ℝ) : 0 ≤ radialKernel χ t := by
  rcases lt_or_ge |t| (1/2) with h | h
  · refine mul_nonneg (χ.bounds _).1 (sub_nonneg.mpr ?_)
    have h1 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).mpr (h.trans (by norm_num))
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith)
      (by linarith [sq_nonneg t]) (by norm_num)
  · exact (radialKernel_high χ h).ge

theorem radialKernel_bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, radialKernel χ t ≤ K := by
  have hc : HasCompactSupport (radialKernel χ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(1/2 : ℝ)) (b := 1/2)) fun t ht => ?_
    refine radialKernel_high χ (le_of_not_gt fun h => ht ?_)
    have := abs_lt.mp h
    exact ⟨this.1.le, this.2.le⟩
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous (radialKernel_contDiff χ).continuous
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun t => (le_abs_self _).trans (hK t)⟩

theorem radialSmooth_contDiff : ContDiff ℝ (⊤ : ℕ∞) (radialSmooth χ) :=
  ((contDiff_id.pow 2).div_const 2).add (contDiff_twicePrim (radialKernel_contDiff χ))

theorem hasDerivAt_radialSmooth (r : ℝ) :
    HasDerivAt (radialSmooth χ) (r + prim (radialKernel χ) r) r := by
  have h := ((hasDerivAt_pow 2 r).div_const 2).add
    (hasDerivAt_twicePrim (radialKernel_contDiff χ).continuous r)
  refine h.congr_deriv ?_
  simp

theorem hasDerivAt_radialSlope (r : ℝ) :
    HasDerivAt (fun r => r + prim (radialKernel χ) r) (1 + radialKernel χ r) r :=
  (hasDerivAt_id r).add (hasDerivAt_prim (radialKernel_contDiff χ).continuous r)

theorem prim_radialKernel_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ prim (radialKernel χ) r :=
  intervalIntegral.integral_nonneg hr fun t _ => radialKernel_nonneg χ t

theorem radialG_eq {r : ℝ} (hr : 0 ≤ r) : radialG χ r = radialSmooth χ r := by
  have hk := (radialKernel_contDiff χ).continuous
  have h1 : (∫ t in (0 : ℝ)..r, (r - t)) = r ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp
    ring
  unfold radialG radialSmooth twicePrim
  rw [← h1, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hr] at ht
    simp only [radialKernel, abs_of_nonneg ht.1]
    ring
  · exact (continuous_const.sub continuous_id).intervalIntegrable _ _
  · exact ((continuous_const.sub continuous_id).mul hk).intervalIntegrable _ _

theorem radialSmooth_small {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/4) :
    radialSmooth χ r = 1 - Real.sqrt (1 - r ^ 2) := by
  rw [← radialG_eq χ hr]
  unfold radialG
  have hpos : ∀ t ∈ uIcc 0 r, 0 < 1 - t ^ 2 := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    nlinarith [ht.1, ht.2]
  rw [intervalIntegral.integral_congr (g := fun t => (r - t) * (1 - t ^ 2) ^ (-(3/2 : ℝ)))]
  swap
  · intro t ht
    rw [uIcc_of_le hr] at ht
    change (r - t) * (χ.f t * (1 - t ^ 2) ^ (-(3/2 : ℝ)) + (1 - χ.f t)) = _
    rw [χ.one t (ht.2.trans h)]
    ring
  have hd : ∀ t ∈ uIcc 0 r, HasDerivAt (fun t => (r * t - 1) * (1 - t ^ 2) ^ (-(1/2 : ℝ)))
      ((r - t) * (1 - t ^ 2) ^ (-(3/2 : ℝ))) t := by
    intro t ht
    have hx := hpos t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h2 := h1.rpow_const (p := -(1/2 : ℝ)) (Or.inl hx.ne')
    have h3 := (((hasDerivAt_id t).const_mul r).sub_const 1).mul h2
    refine h3.congr_deriv ?_
    have e : (1 - t ^ 2) ^ (-(1/2 : ℝ)) = (1 - t ^ 2) ^ (-(3/2 : ℝ)) * (1 - t ^ 2) := by
      rw [← Real.rpow_add_one hx.ne']
      norm_num
    rw [show (-(1/2 : ℝ)) - 1 = -(3/2) by norm_num, e]
    simp only [id]
    ring
  have hci : IntervalIntegrable (fun t => (r - t) * (1 - t ^ 2) ^ (-(3/2 : ℝ))) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.sub continuousOn_id).mul ?_
    exact (continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
      fun t ht => Or.inl (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
  have hx := hpos r right_mem_uIcc
  have e : (1 - r ^ 2) ^ (-(1/2 : ℝ)) * (1 - r ^ 2) = Real.sqrt (1 - r ^ 2) := by
    rw [← Real.rpow_add_one hx.ne', Real.sqrt_eq_rpow]
    norm_num
  have e2 : (r * r - 1) * (1 - r ^ 2) ^ (-(1/2 : ℝ)) = -Real.sqrt (1 - r ^ 2) := by
    rw [← e]
    ring
  rw [e2]
  simp
  ring

theorem radialSmooth_high {r : ℝ} (hr : 1/2 ≤ r) :
    radialSmooth χ r = r ^ 2 / 2 + prim (radialKernel χ) (1/2) * r -
      prim (fun t => t * radialKernel χ t) (1/2) := by
  have hk := (radialKernel_contDiff χ).continuous
  have hk' : Continuous fun t => t * radialKernel χ t := continuous_id.mul hk
  have hz : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 1/2 ≤ t → f t = 0) → prim f r = prim f (1/2) := by
    intro f hf h0
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (1/2)) (hf.intervalIntegrable (1/2) r)
    have h2 : (∫ t in (1/2 : ℝ)..r, f t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le hr] at ht
        exact h0 t ht.1
    unfold prim
    rw [← h1, h2, add_zero]
  have hh : ∀ t : ℝ, 1/2 ≤ t → radialKernel χ t = 0 :=
    fun t ht => radialKernel_high χ (ht.trans (le_abs_self t))
  rw [radialSmooth, twicePrim_eq hk, hz _ hk hh, hz _ hk' fun t ht => by simp [hh t ht]]
  ring

theorem half_sq_le_radialSmooth {r : ℝ} (hr : 0 ≤ r) : r ^ 2 / 2 ≤ radialSmooth χ r := by
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr fun t ht => ?_)
  exact mul_nonneg (sub_nonneg.mpr ht.2) (radialKernel_nonneg χ t)

section Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A convex function of the line which increases on the half line, read on the norm. -/
theorem convexOn_norm {G : ℝ → ℝ} (hc : ConvexOn ℝ univ G) (hm : MonotoneOn G (Ici 0)) :
    ConvexOn ℝ univ (fun z : E => G ‖z‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine le_trans ?_ (hc.2 (mem_univ ‖x‖) (mem_univ ‖y‖) ha hb hab)
  refine hm (norm_nonneg _) ?_ ?_
  · exact add_nonneg (smul_nonneg ha (norm_nonneg _)) (smul_nonneg hb (norm_nonneg _))
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    rfl

theorem radialSmooth_convex : ConvexOn ℝ univ (radialSmooth χ) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun r => (hasDerivAt_radialSmooth χ r).differentiableAt) ?_
  rw [show deriv (radialSmooth χ) = fun r => r + prim (radialKernel χ) r from
    funext fun r => (hasDerivAt_radialSmooth χ r).deriv]
  refine monotone_of_deriv_nonneg (fun r => (hasDerivAt_radialSlope χ r).differentiableAt)
    fun r => ?_
  rw [(hasDerivAt_radialSlope χ r).deriv]
  linarith [radialKernel_nonneg χ r]

theorem radialSmooth_monotone : MonotoneOn (radialSmooth χ) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (radialSmooth_contDiff χ).continuous.continuousOn
    (fun r _ => (hasDerivAt_radialSmooth χ r).differentiableAt.differentiableWithinAt)
    fun r hr => ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_radialSmooth χ r).deriv]
  exact add_nonneg (le_of_lt hr) (prim_radialKernel_nonneg χ (le_of_lt hr))

/-- The radial extension on vectors. -/
@[expose] noncomputable def radialNorm (z : E) : ℝ := radialSmooth χ ‖z‖

theorem radialNorm_contDiff : ContDiff ℝ (⊤ : ℕ∞) (radialNorm χ : E → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : E => 1 - Real.sqrt (1 - ‖w‖ ^ 2)) 0 := by
      refine contDiffAt_const.sub ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt ?_)
      simp
    refine h0.congr_of_eventuallyEq ?_
    have : ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < 1/4 := by
      refine continuous_norm.continuousAt.eventually_lt_const ?_
      simp
    filter_upwards [this] with w hw
    exact radialSmooth_small χ (norm_nonneg _) hw.le
  · exact (radialSmooth_contDiff χ).contDiffAt.comp z (contDiffAt_norm ℝ hz)

theorem radialNorm_convex : ConvexOn ℝ univ (radialNorm χ : E → ℝ) :=
  convexOn_norm (radialSmooth_convex χ) (radialSmooth_monotone χ)

/-- A quadratic dominates the Hessian of the radial extension. -/
theorem radialNorm_hess_le [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z h : E,
      fderiv ℝ (fderiv ℝ (radialNorm χ)) z h h ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := radialKernel_bounded χ
  refine ⟨1 + K, by positivity, fun z h => ?_⟩
  set C := 1 + K with hC
  let H : ℝ → ℝ := fun r => C * r ^ 2 / 2 - radialSmooth χ r
  have hH : ∀ r, HasDerivAt H (C * r - (r + prim (radialKernel χ) r)) r := by
    intro r
    have h1 := (((hasDerivAt_id r).pow 2).const_mul C).div_const 2
    refine (h1.sub (hasDerivAt_radialSmooth χ r)).congr_deriv ?_
    simp
    ring
  have hH' : ∀ r, HasDerivAt (fun r => C * r - (r + prim (radialKernel χ) r))
      (C - (1 + radialKernel χ r)) r := by
    intro r
    refine (((hasDerivAt_id r).const_mul C).sub (hasDerivAt_radialSlope χ r)).congr_deriv ?_
    simp
  have hmono : Monotone fun r => C * r - (r + prim (radialKernel χ) r) := by
    refine monotone_of_deriv_nonneg (fun r => (hH' r).differentiableAt) fun r => ?_
    rw [(hH' r).deriv, hC]
    linarith [hb r]
  have hHc : ConvexOn ℝ univ H := by
    refine Monotone.convexOn_univ_of_deriv (fun r => (hH r).differentiableAt) ?_
    rwa [show deriv H = fun r => C * r - (r + prim (radialKernel χ) r) from
      funext fun r => (hH r).deriv]
  have hHm : MonotoneOn H (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun r _ => (hH r).continuousAt.continuousWithinAt)
      (fun r _ => (hH r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    rw [(hH r).deriv]
    have h0 : prim (radialKernel χ) 0 = 0 := by simp [prim]
    have := hmono (le_of_lt hr)
    simp only [h0, mul_zero, add_zero, sub_zero] at this
    exact this
  let Q : E → ℝ := fun w => C / 2 * ‖w‖ ^ 2
  have hQ : ContDiff ℝ 2 Q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hG : ContDiff ℝ 2 (radialNorm χ : E → ℝ) :=
    (radialNorm_contDiff χ).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hconv : ConvexOn ℝ univ (fun w : E => Q w - radialNorm χ w) := by
    refine (convexOn_norm (E := E) hHc hHm).congr fun w _ => ?_
    change C * ‖w‖ ^ 2 / 2 - radialSmooth χ ‖w‖ = C / 2 * ‖w‖ ^ 2 - radialSmooth χ ‖w‖
    ring
  have h1 := fderiv2_nonneg_of_convex hconv (hQ.sub hG) z h
  have hsub : fderiv ℝ (fderiv ℝ fun w : E => Q w - radialNorm χ w) z =
      fderiv ℝ (fderiv ℝ Q) z - fderiv ℝ (fderiv ℝ (radialNorm χ)) z := by
    have e : (fderiv ℝ fun w : E => Q w - radialNorm χ w) =
        fun y => fderiv ℝ Q y - fderiv ℝ (radialNorm χ) y := by
      funext y
      exact fderiv_fun_sub (hQ.differentiable (by simp) y) (hG.differentiable (by simp) y)
    rw [e]
    exact fderiv_fun_sub ((hQ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z)
      ((hG.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z)
  have h2 : fderiv ℝ (fderiv ℝ Q) z h h = C * ‖h‖ ^ 2 := by
    have h1 : ∀ y : E, HasFDerivAt Q (C • innerSL ℝ y) y := by
      intro y
      refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (C / 2)).congr_fderiv ?_
      ext v
      simp
      ring
    have h2 : fderiv ℝ Q = fun y => C • innerSL ℝ y := funext fun y => (h1 y).fderiv
    rw [h2]
    have h3 : HasFDerivAt (fun y : E => C • innerSL ℝ y)
        (C • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) z :=
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt).const_smul C
    rw [h3.fderiv]
    change C * (innerSL ℝ h) h = _
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [hsub] at h1
  simp only [_root_.sub_apply] at h1
  linarith

theorem radialNorm_temperate [FiniteDimensional ℝ E] :
    Function.HasTemperateGrowth (radialNorm χ : E → ℝ) := by
  let θ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let η : ContDiffBump (0 : ℝ) := ⟨1/2, 3/4, by norm_num, by norm_num⟩
  let k : ℝ → ℝ := fun s => η s * Real.sqrt (1 - s)
  have hk : Function.HasTemperateGrowth k := by
    refine HasCompactSupport.hasTemperateGrowth (η.hasCompactSupport.mul_right) ?_
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s < 1
    · exact η.contDiff.contDiffAt.mul ((contDiffAt_const.sub contDiffAt_id).sqrt
        (by change (1 : ℝ) - s ≠ 0; linarith))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ t in 𝓝 s, 3/4 < t :=
        eventually_gt_nhds (lt_of_lt_of_le (by norm_num) (not_lt.mp hs))
      filter_upwards [this] with t ht
      have : η t = 0 := by
        refine η.zero_of_le_dist ?_
        rw [Real.dist_eq, sub_zero]
        exact ht.le.trans (le_abs_self t)
      simp [k, this]
  have hsq : ∀ r : ℝ, Function.HasTemperateGrowth fun z : E => (1 + ‖z‖ ^ 2) ^ r :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow E
  have hθ : Function.HasTemperateGrowth fun z : E => θ z :=
    θ.hasCompactSupport.hasTemperateGrowth θ.contDiff
  have hin : Function.HasTemperateGrowth fun z : E => θ z * radialNorm χ z :=
    (θ.hasCompactSupport.mul_right).hasTemperateGrowth
      (θ.contDiff.mul (radialNorm_contDiff χ))
  set c1 := prim (radialKernel χ) (1/2) with hc1
  set c0 := prim (fun t => t * radialKernel χ t) (1/2) with hc0
  have hout : Function.HasTemperateGrowth fun z : E => (1 - θ z) *
      (‖z‖ ^ 2 / 2 + c1 * ((1 + ‖z‖ ^ 2) ^ (1/2 : ℝ) * k ((1 + ‖z‖ ^ 2) ^ (-1 : ℝ))) - c0) := by
    refine ((Function.HasTemperateGrowth.const 1).sub hθ).mul ?_
    refine Function.HasTemperateGrowth.sub (Function.HasTemperateGrowth.add ?_ ?_)
      (Function.HasTemperateGrowth.const c0)
    · exact (Function.hasTemperateGrowth_norm_sq E).mul (Function.HasTemperateGrowth.const (2⁻¹))
    · exact (Function.HasTemperateGrowth.const c1).mul ((hsq _).mul (hk.comp (hsq _)))
  have he : (radialNorm χ : E → ℝ) = (fun z => θ z * radialNorm χ z) + fun z => (1 - θ z) *
      (‖z‖ ^ 2 / 2 + c1 * ((1 + ‖z‖ ^ 2) ^ (1/2 : ℝ) * k ((1 + ‖z‖ ^ 2) ^ (-1 : ℝ))) - c0) := by
    funext z
    change radialNorm χ z = θ z * radialNorm χ z + (1 - θ z) *
      (‖z‖ ^ 2 / 2 + c1 * ((1 + ‖z‖ ^ 2) ^ (1/2 : ℝ) * k ((1 + ‖z‖ ^ 2) ^ (-1 : ℝ))) - c0)
    rcases le_or_gt ‖z‖ 1 with h | h
    · have : θ z = 1 := θ.one_of_mem_closedBall (by simpa using h)
      rw [this]
      ring
    have hn : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
    have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : (2 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by nlinarith
    have hη : η ((1 + ‖z‖ ^ 2) ^ (-1 : ℝ)) = 1 := by
      refine η.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.rpow_neg_one, Real.norm_of_nonneg (by positivity),
        show η.rIn = 1/2 from rfl, one_div]
      exact inv_anti₀ two_pos h2
    have hroot : (1 + ‖z‖ ^ 2) ^ (1/2 : ℝ) * Real.sqrt (1 - (1 + ‖z‖ ^ 2) ^ (-1 : ℝ)) =
        ‖z‖ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hpos.le, Real.rpow_neg_one, mul_sub, mul_one,
        mul_inv_cancel₀ hn, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
    have hval : radialNorm χ z = ‖z‖ ^ 2 / 2 + c1 * ‖z‖ - c0 :=
      radialSmooth_high χ (by linarith)
    simp only [k, hη, one_mul, hroot]
    rw [hval]
    ring
  rw [he]
  exact hin.add hout

end Norm

end SigmaModel.ConditionalConvexity
