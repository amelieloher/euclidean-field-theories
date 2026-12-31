module

public import SigmaModel.Proofs.Stiff.GluedCovariance.Calculus
public import SigmaModel.Proofs.Stiff.DiskCovariance.Profiles
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# GluedCovariance: the smoothed site term is convex with a bounded Hessian (P2:L2784–2798)

The site term of one wall index, centred at the pole, is a twice primitive of a nonnegative
density evaluated at the radial function of `‖v‖`. It is smooth with temperate growth and convex,
and its second derivative is bounded on the whole plane (for each wall index).

Parts of the densities and of the penalty and wall formulas are adapted from the files `Radial`,
`Penalty`, `Primitives` and `Site` of `SigmaModel/Proofs/Stiff/Convexity`; they are repeated here
so that this folder does not import that one.
-/

public section

namespace SigmaModel.GluedCovariance

open MeasureTheory Set Filter intervalIntegral SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

/-! ## The radial function -/

section Radial

variable (χ : PassProfile (1/4) (1/2))

/-- The part of the radial second derivative above one, extended evenly. -/
private noncomputable def radW (t : ℝ) : ℝ := χ.f |t| * ((1 - t ^ 2) ^ (-(3/2 : ℝ)) - 1)

private noncomputable def radG (r : ℝ) : ℝ := r ^ 2 / 2 + secondPrim (radW χ) r

private theorem radW_high {t : ℝ} (ht : 1/2 ≤ |t|) : radW χ t = 0 := by
  rw [radW, χ.zero _ ht, zero_mul]

private theorem radW_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (radW χ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hp : ∀ s : ℝ, |s| < 1 →
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun t => (1 - t ^ 2) ^ (-(3/2 : ℝ)) - 1) s := by
    intro s hs
    have h1 : 1 - s ^ 2 ≠ 0 := by
      have := (sq_lt_one_iff_abs_lt_one s).mpr hs
      linarith
    exact ((contDiffAt_const.sub (contDiffAt_id.pow 2)).rpow_const_of_ne h1).sub contDiffAt_const
  by_cases h0 : |t| < 1/4
  · refine (hp t (h0.trans (by norm_num))).congr_of_eventuallyEq ?_
    have : ∀ᶠ s in 𝓝 t, |s| < 1/4 := continuous_abs.continuousAt.eventually_lt_const h0
    filter_upwards [this] with s hs
    rw [radW, χ.one _ hs.le, one_mul]
  by_cases h1 : |t| < 1
  · have ht : t ≠ 0 := by
      rintro rfl
      norm_num at h0
    exact (χ.smooth.contDiffAt.comp t (contDiffAt_norm ℝ ht)).mul (hp t h1)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have : ∀ᶠ s in 𝓝 t, 1/2 < |s| :=
      continuous_abs.continuousAt.eventually_const_lt (by linarith)
    filter_upwards [this] with s hs
    exact radW_high χ hs.le

private theorem radW_nonneg (t : ℝ) : 0 ≤ radW χ t := by
  by_cases h : 1/2 ≤ |t|
  · exact (radW_high χ h).ge
  have h1 : |t| < 1 := by linarith [not_le.mp h]
  have h2 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).mpr h1
  refine mul_nonneg (χ.bounds _).1 (sub_nonneg.mpr ?_)
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith)
    (by linarith [sq_nonneg t]) (by norm_num)

private theorem radW_bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, radW χ t ≤ K := by
  have hs : HasCompactSupport (radW χ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (1/2)) fun t ht => ?_
    refine radW_high χ (le_of_lt ?_)
    simpa using ht
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuous (radW_smooth χ).continuous
  exact ⟨K, (norm_nonneg _).trans (hK 0), fun t => (le_abs_self _).trans (hK t)⟩

private theorem radG_eq_radialG {r : ℝ} (hr : 0 ≤ r) : radialG χ r = radG χ r := by
  have hw := (radW_smooth χ).continuous
  have h1 : ∫ t in (0 : ℝ)..r, (r - t) = r ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  unfold radialG radG secondPrim
  rw [← h1, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hr] at ht
    simp only [radW, abs_of_nonneg ht.1]
    ring
  · exact (continuous_const.sub continuous_id).intervalIntegrable _ _
  · exact ((continuous_const.sub continuous_id).mul hw).intervalIntegrable _ _

private theorem radG_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (radG χ) :=
  ((contDiff_id.pow 2).div_const 2).add (contDiff_secondPrim (radW_smooth χ))

private theorem radG_hasDerivAt (r : ℝ) :
    HasDerivAt (radG χ) (r + primZero (radW χ) r) r := by
  refine (((hasDerivAt_pow 2 r).div_const 2).add
    (hasDerivAt_secondPrim (radW_smooth χ).continuous r)).congr_deriv ?_
  norm_num

private theorem radG_slope (r : ℝ) :
    HasDerivAt (fun s => s + primZero (radW χ) s) (1 + radW χ r) r :=
  (hasDerivAt_id r).add (hasDerivAt_primZero (radW_smooth χ).continuous r)

private theorem radG_deriv : deriv (radG χ) = fun s => s + primZero (radW χ) s :=
  funext fun r => (radG_hasDerivAt χ r).deriv

private theorem radG_convex : ConvexOn ℝ univ (radG χ) := by
  refine Monotone.convexOn_univ_of_deriv (fun r => (radG_hasDerivAt χ r).differentiableAt) ?_
  rw [radG_deriv]
  refine monotone_of_deriv_nonneg (fun r => (radG_slope χ r).differentiableAt) fun r => ?_
  rw [(radG_slope χ r).deriv]
  linarith [radW_nonneg χ r]

private theorem radG_monotone : MonotoneOn (radG χ) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (radG_smooth χ).continuous.continuousOn
    (fun r _ => (radG_hasDerivAt χ r).differentiableAt.differentiableWithinAt) fun r hr => ?_
  rw [interior_Ici] at hr
  rw [(radG_hasDerivAt χ r).deriv]
  exact add_nonneg (le_of_lt hr) (intervalIntegral.integral_nonneg (le_of_lt hr)
    fun t _ => radW_nonneg χ t)

/-- The radial function less a large parabola is concave and decreasing on the half line. -/
private theorem radG_sub_sq {W : ℝ} (hW : ∀ t, 1 + radW χ t ≤ W) :
    ConcaveOn ℝ univ (fun r => radG χ r - W * r ^ 2 / 2) ∧
      AntitoneOn (fun r => radG χ r - W * r ^ 2 / 2) (Ici 0) := by
  set h := fun r => radG χ r - W * r ^ 2 / 2 with hh
  have hd : ∀ r, HasDerivAt h (r + primZero (radW χ) r - W * r) r := by
    intro r
    refine ((radG_hasDerivAt χ r).sub
      (((hasDerivAt_pow 2 r).const_mul W).div_const 2)).congr_deriv ?_
    push_cast
    ring
  have he : deriv h = fun r => r + primZero (radW χ) r - W * r := funext fun r => (hd r).deriv
  have hd2 : ∀ r, HasDerivAt (fun r => r + primZero (radW χ) r - W * r) (1 + radW χ r - W) r := by
    intro r
    refine ((radG_slope χ r).sub ((hasDerivAt_id r).const_mul W)).congr_deriv ?_
    ring
  have hanti : Antitone (deriv h) := by
    rw [he]
    refine antitone_of_deriv_nonpos (fun r => (hd2 r).differentiableAt) fun r => ?_
    rw [(hd2 r).deriv]
    linarith [hW r]
  refine ⟨hanti.concaveOn_univ_of_deriv fun r => (hd r).differentiableAt, ?_⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
  rw [interior_Ici] at hr
  have h0 : deriv h 0 = 0 := by
    rw [he]
    simp [primZero]
  exact h0 ▸ hanti (le_of_lt hr)

variable {d : ℕ}

/-- The radial function of the norm. -/
private noncomputable def radN (v : Amb d) : ℝ := radG χ ‖v‖

private theorem radN_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (radN χ : Amb d → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases h : ‖v‖ < 1/4
  · have h1 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun u : Amb d => 1 - Real.sqrt (1 - ‖u‖ ^ 2)) v := by
      have h2 : 1 - ‖v‖ ^ 2 ≠ 0 := by
        have := norm_nonneg v
        have : ‖v‖ ^ 2 < 1 := by nlinarith
        linarith
      exact contDiffAt_const.sub ((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt h2)
    refine h1.congr_of_eventuallyEq ?_
    have : ∀ᶠ u in 𝓝 v, ‖u‖ < 1/4 := continuous_norm.continuousAt.eventually_lt_const h
    filter_upwards [this] with u hu
    rw [radN, ← radG_eq_radialG χ (norm_nonneg u),
      DiskCovariance.radialG_eq χ (norm_nonneg u) hu.le]
  · have hv : v ≠ 0 := by
      rintro rfl
      norm_num at h
    exact (radG_smooth χ).contDiffAt.comp v (contDiffAt_norm ℝ hv)

private theorem radN_convex : ConvexOn ℝ univ (radN χ : Amb d → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : ‖a • x + b • y‖ ≤ a • ‖x‖ + b • ‖y‖ :=
    (convexOn_univ_norm (E := Amb d)).2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 : a • ‖x‖ + b • ‖y‖ ∈ Ici (0 : ℝ) :=
    add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y))
  exact (radG_monotone χ (norm_nonneg (a • x + b • y)) h2 h1).trans
    ((radG_convex χ).2 (mem_univ _) (mem_univ _) ha hb hab)

private theorem half_sq_le_radN (v : Amb d) : ‖v‖ ^ 2 / 2 ≤ radN χ v :=
  le_add_of_nonneg_right (intervalIntegral.integral_nonneg (norm_nonneg v)
    fun t ht => mul_nonneg (sub_nonneg.2 ht.2) (radW_nonneg χ t))

private theorem radN_hess : ∃ W : ℝ, 0 ≤ W ∧ ∀ v : Amb d,
    ‖fderiv ℝ (fderiv ℝ (radN χ : Amb d → ℝ)) v‖ ≤ W := by
  obtain ⟨K, hK0, hK⟩ := radW_bounded χ
  set W := 1 + K with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨W, hW0, fun v => ?_⟩
  obtain ⟨hcc, hanti⟩ := radG_sub_sq χ (W := W) fun t => by linarith [hK t]
  have h2 : ContDiff ℝ 2 (radN χ : Amb d → ℝ) :=
    (radN_smooth χ).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  -- The parabola less the radial function is convex.
  set q : Amb d → ℝ := fun u => W / 2 * ‖u‖ ^ 2 - radN χ u with hq
  have hqc : ConvexOn ℝ univ q := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 : ‖a • x + b • y‖ ≤ a • ‖x‖ + b • ‖y‖ :=
      (convexOn_univ_norm (E := Amb d)).2 (mem_univ x) (mem_univ y) ha hb hab
    have h3 : a • ‖x‖ + b • ‖y‖ ∈ Ici (0 : ℝ) :=
      add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y))
    have h4 := hanti (norm_nonneg (a • x + b • y)) h3 h1
    have h5 := hcc.2 (mem_univ ‖x‖) (mem_univ ‖y‖) ha hb hab
    have h6 := h5.trans h4
    simp only [smul_eq_mul] at h6
    simp only [hq, radN, smul_eq_mul]
    linarith
  have hqs : ContDiff ℝ 2 q := (contDiff_const.mul (contDiff_norm_sq ℝ)).sub h2
  have hDq : ∀ u : Amb d, fderiv ℝ q u = W • innerSL ℝ u - fderiv ℝ (radN χ) u := by
    intro u
    have h1 := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (W / 2)).sub
      (h2.differentiable (by simp) u).hasFDerivAt
    refine h1.fderiv.trans ?_
    congr 1
    ext w
    simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hD2q : ∀ u w : Amb d, fderiv ℝ (fderiv ℝ q) v u w =
      W * inner ℝ u w - fderiv ℝ (fderiv ℝ (radN χ)) v u w := by
    intro u w
    have h1 : HasFDerivAt (fun u : Amb d => W • innerSL ℝ u) (W • (innerSL ℝ : Amb d →L[ℝ] _)) v :=
      (innerSL ℝ : Amb d →L[ℝ] Amb d →L[ℝ] ℝ).hasFDerivAt.const_smul W
    have h3 : DifferentiableAt ℝ (fderiv ℝ (radN χ : Amb d → ℝ)) v :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) v
    have e : fderiv ℝ q = fun u => W • innerSL ℝ u - fderiv ℝ (radN χ) u := funext hDq
    rw [e, (h1.fun_sub h3.hasFDerivAt).fderiv]
    rfl
  have hn : ∀ u : Amb d, 0 ≤ fderiv ℝ (fderiv ℝ (radN χ)) v u u := fun u =>
    fderiv2_self_nonneg (radN_convex χ) h2 v u
  have hu : ∀ u : Amb d, fderiv ℝ (fderiv ℝ (radN χ)) v u u ≤ W * ‖u‖ ^ 2 := by
    intro u
    have h1 := fderiv2_self_nonneg hqc hqs v u
    rw [hD2q, real_inner_self_eq_norm_sq] at h1
    linarith
  have hsym : ∀ u w : Amb d, fderiv ℝ (fderiv ℝ (radN χ)) v u w =
      fderiv ℝ (fderiv ℝ (radN χ)) v w u := fun u w =>
    (h2.contDiffAt.isSymmSndFDerivAt (by simp)).eq u w
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hW0 fun u w => ?_
  rw [Real.norm_eq_abs]
  exact abs_form_le _ hsym hn hW0 hu u w

private theorem radN_temperate : Function.HasTemperateGrowth (radN χ : Amb d → ℝ) := by
  set c₁ := primZero (radW χ) (1/2) with hc₁
  set c₂ := -primZero (fun t => t * radW χ t) (1/2) with hc₂
  set bump : ContDiffBump (0 : ℝ) := ⟨16/17, 33/34, by norm_num, by norm_num⟩ with hbump
  set m : ℝ → ℝ := fun y => bump y * Real.sqrt (1 - y) with hm
  have hms : ContDiff ℝ (↑(⊤ : ℕ∞)) m := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y < 1
    · exact bump.contDiffAt.mul ((contDiffAt_const.sub contDiffAt_id).sqrt (by
        simp only [id_eq]
        linarith))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ z in 𝓝 y, 33/34 < z := eventually_gt_nhds (by linarith [not_lt.mp hy])
      filter_upwards [this] with z hz
      have h0 : bump z = 0 := by
        refine bump.zero_of_le_dist ?_
        rw [hbump, Real.dist_eq, sub_zero]
        exact hz.le.trans (le_abs_self z)
      simp [hm, h0]
  have hmc : HasCompactSupport m := bump.hasCompactSupport.mul_right
  have h1 : Function.HasTemperateGrowth (fun v : Amb d => (1 + ‖v‖ ^ 2) ^ (1/2 : ℝ)) :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (Amb d) (1/2)
  have h2 : Function.HasTemperateGrowth (fun v : Amb d => (1 + ‖v‖ ^ 2) ^ (-1 : ℝ)) :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (Amb d) (-1)
  have h3 : Function.HasTemperateGrowth (fun v : Amb d => (1 + ‖v‖ ^ 2) ^ (1 : ℝ)) :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (Amb d) 1
  set T : Amb d → ℝ := fun v => ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) - 1) * (2 : ℝ)⁻¹ +
    c₁ * ((1 + ‖v‖ ^ 2) ^ (1/2 : ℝ) * m ((1 + ‖v‖ ^ 2) ^ (-1 : ℝ))) + c₂ with hT
  have hTt : Function.HasTemperateGrowth T :=
    (((h3.sub (.const 1)).mul (.const _)).add ((Function.HasTemperateGrowth.const c₁).mul
      (h1.mul ((temperate_of_compactSupport hms hmc).comp h2)))).add (.const c₂)
  have hfar : ∀ v : Amb d, 1/2 ≤ ‖v‖ → radN χ v - T v = 0 := by
    intro v hv
    set r := ‖v‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg v
    have hq : 0 < 1 + r ^ 2 := by positivity
    have hy : (1 + r ^ 2)⁻¹ ≤ 4/5 := by
      rw [inv_le_comm₀ hq (by norm_num)]
      nlinarith
    have hb1 : bump ((1 + r ^ 2)⁻¹) = 1 := by
      refine bump.one_of_mem_closedBall ?_
      rw [hbump, Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_pos (inv_pos.2 hq)]
      exact hy.trans (by norm_num)
    have hS : (1 + r ^ 2) ^ (1/2 : ℝ) * m ((1 + r ^ 2) ^ (-1 : ℝ)) = r := by
      rw [Real.rpow_neg_one, ← Real.sqrt_eq_rpow]
      simp only [hm, hb1, one_mul]
      rw [← Real.sqrt_mul hq.le, mul_sub, mul_one, mul_inv_cancel₀ hq.ne',
        add_sub_cancel_left, Real.sqrt_sq hr0]
    have hG : radN χ v = r ^ 2 / 2 + c₁ * r + c₂ := by
      have hw := (radW_smooth χ).continuous
      have htail : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 1/2 ≤ t → f t = 0) →
          primZero f r = primZero f (1/2) := by
        intro f hf h0
        unfold primZero
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable 0 (1/2)) (hf.intervalIntegrable (1/2) r),
          add_eq_left, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro t ht
          rw [uIcc_of_le hv] at ht
          exact h0 t ht.1
      have h0 : ∀ t : ℝ, 1/2 ≤ t → radW χ t = 0 := fun t ht =>
        radW_high χ (ht.trans (le_abs_self t))
      rw [radN, radG, ← hr, secondPrim_eq hw, htail _ hw h0,
        htail (fun t => t * radW χ t) (continuous_id.mul hw) (fun t ht => by simp [h0 t ht]),
        hc₁, hc₂]
      ring
    simp only [hT, ← hr]
    rw [hG, hS, Real.rpow_one]
    ring
  have hTs : ContDiff ℝ (↑(⊤ : ℕ∞)) T := hTt.1
  have hd : Function.HasTemperateGrowth (fun v => radN χ v - T v) := by
    refine temperate_of_compactSupport ((radN_smooth χ).sub hTs) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (1/2)) fun v hv => ?_
    refine hfar v (le_of_lt ?_)
    simpa using hv
  have e : (radN χ : Amb d → ℝ) = fun v => (radN χ v - T v) + T v := by
    funext v
    ring
  rw [e]
  exact hd.add hTt

end Radial

/-! ## The densities -/

/-- A smooth nonnegative density supported in `[s₀, s₁]` with `0 < s₀`. -/
structure SiteProfile (k : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) k
  nonneg : ∀ t, 0 ≤ k t
  pos : 0 < s₀
  le : s₀ ≤ s₁
  low : ∀ t ≤ s₀, k t = 0
  high : ∀ t, s₁ ≤ t → k t = 0

namespace SiteProfile

variable {k : ℝ → ℝ} {s₀ s₁ : ℝ} (h : SiteProfile k s₀ s₁)
include h

private theorem prim_low {r : ℝ} (hr : r ≤ s₀) : primZero k r = 0 := by
  unfold primZero
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    exact h.low t (ht.2.trans (max_le h.pos.le hr))

private theorem prim_nonneg (r : ℝ) : 0 ≤ primZero k r := by
  rcases le_total 0 r with hr | hr
  · exact intervalIntegral.integral_nonneg hr fun t _ => h.nonneg t
  · exact (h.prim_low (hr.trans h.pos.le)).ge

private theorem prim_mono : Monotone (primZero k) :=
  monotone_of_deriv_nonneg
    (fun r => (hasDerivAt_primZero h.smooth.continuous r).differentiableAt)
    fun r => by
      rw [(hasDerivAt_primZero h.smooth.continuous r).deriv]
      exact h.nonneg r

omit h in
private theorem prim_tail {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, s₁ ≤ t → f t = 0) {r : ℝ}
    (hr : s₁ ≤ r) : primZero f r = primZero f s₁ := by
  unfold primZero
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 s₁) (hf.intervalIntegrable s₁ r),
    add_eq_left, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    rw [uIcc_of_le hr] at ht
    exact h0 t ht.1

private theorem prim_le (r : ℝ) : primZero k r ≤ primZero k s₁ := by
  rcases le_total r s₁ with hr | hr
  · exact h.prim_mono hr
  · exact (prim_tail h.smooth.continuous h.high hr).le

private theorem second_high {r : ℝ} (hr : s₁ ≤ r) :
    secondPrim k r = primZero k s₁ * r - primZero (fun t => t * k t) s₁ := by
  rw [secondPrim_eq h.smooth.continuous, prim_tail h.smooth.continuous h.high hr,
    prim_tail (s₁ := s₁) (f := fun t => t * k t) (continuous_id.mul h.smooth.continuous)
      (fun t ht => by simp [h.high t ht]) hr]
  ring

private theorem second_monotone : Monotone (secondPrim k) :=
  monotone_of_deriv_nonneg
    (fun r => (hasDerivAt_secondPrim h.smooth.continuous r).differentiableAt)
    fun r => by
      rw [(hasDerivAt_secondPrim h.smooth.continuous r).deriv]
      exact h.prim_nonneg r

private theorem second_convex : ConvexOn ℝ univ (secondPrim k) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun r => (hasDerivAt_secondPrim h.smooth.continuous r).differentiableAt) ?_
  rw [show deriv (secondPrim k) = primZero k from
    funext fun r => (hasDerivAt_secondPrim h.smooth.continuous r).deriv]
  exact h.prim_mono

private theorem prim_temperate : Function.HasTemperateGrowth (primZero k) := by
  have hk : Function.HasTemperateGrowth k := by
    refine temperate_of_compactSupport h.smooth ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := s₀) (b := s₁)) fun t ht => ?_
    rcases not_and_or.mp ht with ht | ht
    · exact h.low t (le_of_lt (not_le.mp ht))
    · exact h.high t (le_of_lt (not_le.mp ht))
  have e : fderiv ℝ (primZero k) =
      fun r => ContinuousLinearMap.toSpanSingleton ℝ (k r) :=
    funext fun r => (hasDerivAt_primZero h.smooth.continuous r).hasFDerivAt.fderiv
  refine Function.HasTemperateGrowth.of_fderiv (k := 0) (C := primZero k s₁) ?_
    (fun r => (hasDerivAt_primZero h.smooth.continuous r).differentiableAt) fun r => ?_
  · rw [e]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
      (E := ℝ)).toContinuousLinearMap.hasTemperateGrowth.comp hk
  · rw [pow_zero, mul_one, Real.norm_of_nonneg (h.prim_nonneg r)]
    exact h.prim_le r

private theorem second_temperate : Function.HasTemperateGrowth (secondPrim k) := by
  have e : fderiv ℝ (secondPrim k) =
      fun r => ContinuousLinearMap.toSpanSingleton ℝ (primZero k r) :=
    funext fun r => (hasDerivAt_secondPrim h.smooth.continuous r).hasFDerivAt.fderiv
  refine Function.HasTemperateGrowth.of_fderiv (k := 1) (C := primZero k s₁) ?_
    (fun r => (hasDerivAt_secondPrim h.smooth.continuous r).differentiableAt) fun r => ?_
  · rw [e]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
      (E := ℝ)).toContinuousLinearMap.hasTemperateGrowth.comp h.prim_temperate
  · have hα : 0 ≤ primZero k s₁ := h.prim_nonneg _
    have h0 : 0 ≤ secondPrim k r := by
      rcases le_total 0 r with hr | hr
      · exact intervalIntegral.integral_nonneg hr
          fun t ht => mul_nonneg (sub_nonneg.2 ht.2) (h.nonneg t)
      · rw [secondPrim_eq h.smooth.continuous, h.prim_low (hr.trans h.pos.le)]
        have : primZero (fun t => t * k t) r = 0 := by
          unfold primZero
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
          · simp
          · intro t ht
            rw [uIcc_of_ge hr] at ht
            simp [h.low t (ht.2.trans h.pos.le)]
        simp [this]
    rw [pow_one, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    rcases le_total 0 r with hr | hr
    · have h1 : 0 ≤ primZero (fun t => t * k t) r :=
        intervalIntegral.integral_nonneg hr fun t ht => mul_nonneg ht.1 (h.nonneg t)
      rw [secondPrim_eq h.smooth.continuous, abs_of_nonneg hr]
      have h2 := mul_le_mul_of_nonneg_left (h.prim_le r) hr
      nlinarith
    · have h1 : secondPrim k r = 0 := by
        refine le_antisymm ?_ h0
        have h2 := h.second_monotone hr
        rwa [show secondPrim k 0 = 0 by simp [secondPrim]] at h2
      rw [h1]
      exact mul_nonneg hα (by positivity)

/-- The profile of the radial function of the norm. -/
private theorem site (χ : PassProfile (1/4) (1/2)) {d : ℕ} :
    let φ : Amb d → ℝ := fun v => secondPrim k (radN χ v)
    Function.HasTemperateGrowth φ ∧ ConvexOn ℝ univ φ ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ K := by
  intro φ
  have ht : Function.HasTemperateGrowth φ := h.second_temperate.comp (radN_temperate χ)
  have h2 : ContDiff ℝ 2 φ := ht.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hG2 : ContDiff ℝ 2 (radN χ : Amb d → ℝ) :=
    (radN_smooth χ).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨ht, ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, ?_⟩
  · exact (h.second_monotone ((radN_convex χ).2 (mem_univ x) (mem_univ y) ha hb hab)).trans
      (h.second_convex.2 (mem_univ _) (mem_univ _) ha hb hab)
  obtain ⟨W, hW0, hW⟩ := radN_hess (d := d) χ
  set α := primZero k s₁ with hα
  have hα0 : 0 ≤ α := h.prim_nonneg _
  have hs1 : 0 < s₁ := h.pos.trans_le h.le
  set R := 2 * s₁ + 2 with hR
  obtain ⟨n, C, hC⟩ := ht.2 2
  have hC0 : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans (hC 0)
    simpa using h0
  refine ⟨max (max (C * (1 + R) ^ n) (α * W)) 0, le_max_right _ _, fun v => ?_⟩
  by_cases hv : ‖v‖ ≤ R
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    refine (hC v).trans (le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC0
  have hbig : s₁ < radN χ v := by
    have hv' : R < ‖v‖ := not_le.mp hv
    have h1 := half_sq_le_radN χ v
    nlinarith
  have heq : φ =ᶠ[𝓝 v] fun u => α * radN χ u - primZero (fun t => t * k t) s₁ := by
    have : ∀ᶠ u in 𝓝 v, s₁ < radN χ u :=
      (radN_smooth χ).continuous.continuousAt.eventually_const_lt hbig
    filter_upwards [this] with u hu
    exact h.second_high hu.le
  have e1 : fderiv ℝ φ =ᶠ[𝓝 v] fun u => α • fderiv ℝ (radN χ) u := by
    filter_upwards [heq.eventuallyEq_nhds] with u hu
    rw [hu.fderiv_eq, fderiv_sub_const]
    exact fderiv_const_mul (hG2.differentiable (by simp) u) α
  have e2 : fderiv ℝ (fderiv ℝ φ) v = α • fderiv ℝ (fderiv ℝ (radN χ : Amb d → ℝ)) v := by
    rw [e1.fderiv_eq]
    exact fderiv_fun_const_smul
      ((hG2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) v) α
  rw [e2]
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg hα0 hW0) fun a b => ?_
  rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hα0, ← Real.norm_eq_abs, mul_assoc α, mul_assoc α]
  refine mul_le_mul_of_nonneg_left ?_ hα0
  exact ((fderiv ℝ (fderiv ℝ (radN χ : Amb d → ℝ)) v).le_opNorm₂ a b).trans
    (by gcongr; exact hW v)

end SiteProfile

/-! ## The penalty and the wall -/

private noncomputable def penRate (D : Tests) (v : ℝ) : ℝ :=
  growth (fun u => 1 - D.penProfile.f u) (v / (D.kpen*D.δ)) - 1

private noncomputable def penK (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (r : ℝ) : ℝ :=
  χ.f r * (D.ζ * deriv (penRate D) r)

private noncomputable def wallK (D : Tests) (ψ : PassProfile 1 2) (M : ℕ) (r : ℝ) : ℝ :=
  if r < 2*D.σ^2 then deriv (deriv D.wall) r * (1 - ψ.f (M*(2*D.σ^2 - r))) else 0

private theorem penRate_smooth (D : Tests) : ContDiff ℝ (↑(⊤ : ℕ∞)) (penRate D) :=
  ((CompactProfiles.growth_smooth D.penProfile).comp (contDiff_id.div_const _)).sub
    contDiff_const

private theorem penRate_zero {D : Tests} (hk : 0 < D.kpen*D.δ) {v : ℝ} (hv : v ≤ D.kpen*D.δ) :
    penRate D v = 0 := by
  rw [penRate, CompactProfiles.growth_one D.penProfile ((div_le_one hk).2 hv), sub_self]

private theorem penRate_deriv_nonneg {D : Tests} (hk : 0 < D.kpen*D.δ) (r : ℝ) :
    0 ≤ deriv (penRate D) r := by
  have hg := (CompactProfiles.growth_smooth D.penProfile).differentiable (by simp)
  have hd : HasDerivAt (penRate D)
      (deriv (growth (fun u => 1 - D.penProfile.f u)) (r / (D.kpen*D.δ)) *
        (1 / (D.kpen*D.δ))) r :=
    ((hg _).hasDerivAt.comp r ((hasDerivAt_id r).div_const _)).sub_const 1
  rw [hd.deriv, CompactProfiles.growth_deriv]
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) ?_))
    (by positivity)
  by_cases h : r / (D.kpen*D.δ) ≤ 1
  · rw [D.penProfile.one _ h, sub_self, zero_div]
  · exact div_nonneg (sub_nonneg.2 (D.penProfile.bounds _).2)
      (zero_le_one.trans (not_le.1 h).le)

private theorem penExtension_eq_second {D : Tests} (hk : 0 < D.kpen*D.δ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (s : ℝ) :
    penExtension D χ s = secondPrim (penK D χ) s := by
  have hc := (penRate_smooth D).continuous
  have h1 : (fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))) =
      fun r => D.ζ * primZero (penRate D) r := by
    funext r
    unfold Tests.B penalty primZero
    congr 1
    rcases le_total 0 r with hr | hr
    · rw [Real.sq_sqrt (by linarith), mul_div_cancel_left₀ r two_ne_zero]
      rfl
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
      have h0 : ∫ v in (0 : ℝ)..r, penRate D v = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro v hv
          rw [uIcc_of_ge hr] at hv
          exact penRate_zero hk (hv.2.trans hk.le)
      simp [h0]
  have h2 : deriv (fun r => D.ζ * primZero (penRate D) r) = fun r => D.ζ * penRate D r :=
    funext fun r => ((hasDerivAt_primZero hc r).const_mul D.ζ).deriv
  have h3 : deriv (fun r => D.ζ * penRate D r) = fun r => D.ζ * deriv (penRate D) r :=
    funext fun r => deriv_const_mul_field D.ζ
  unfold penExtension secondPrim penK
  simp only [h1, h2, h3, mul_assoc]

private theorem penK_profile (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (hζ : 0 < D.ζ)
    (hk : 0 < D.kpen*D.δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (penK D χ) ∧ (∀ t, 0 ≤ penK D χ t) ∧
      (∀ t ≤ D.kpen*D.δ/2, penK D χ t = 0) ∧ ∀ t, 4*D.σ^2 ≤ t → penK D χ t = 0 := by
  refine ⟨?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv (penRate D)) :=
      (contDiff_infty_iff_deriv.mp (penRate_smooth D)).2
    exact χ.smooth.mul (contDiff_const.mul h1)
  · exact mul_nonneg (χ.bounds t).1 (mul_nonneg hζ.le (penRate_deriv_nonneg hk t))
  · have h1 : penRate D =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds (show t < D.kpen*D.δ by linarith)] with v hv
      exact penRate_zero hk hv.le
    rw [penK, h1.deriv_eq]
    simp
  · rw [penK, χ.zero t ht, zero_mul]

private theorem wallK_profile (D : Tests) (hD : D.Valid) (ψ : PassProfile 1 2) (M : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (wallK D ψ M) ∧ (∀ t, 0 ≤ wallK D ψ M t) ∧
      (∀ t ≤ D.σ^2/4, wallK D ψ M t = 0) ∧ ∀ t, 2*D.σ^2 ≤ t → wallK D ψ M t = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hσ, _, _, _, hws, _, hwc, hw0, _⟩ := hD
  have hσ2 : 0 < D.σ^2 := pow_pos hσ 2
  set A := 2*D.σ^2 with hA
  have hd1 : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (deriv D.wall) (Iio A) :=
    hws.deriv_of_isOpen isOpen_Iio le_rfl
  have hd2 : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (deriv (deriv D.wall)) (Iio A) :=
    hd1.deriv_of_isOpen isOpen_Iio le_rfl
  have hdiff : ∀ x ∈ Iio A, DifferentiableAt ℝ D.wall x := fun x hx =>
    (hws.differentiableOn (by simp) x hx).differentiableAt (isOpen_Iio.mem_nhds hx)
  have hmono : MonotoneOn (deriv D.wall) (Iio A) := hwc.monotoneOn_deriv hdiff
  have hpos : ∀ x < A, 0 ≤ deriv (deriv D.wall) x := by
    intro x hx
    rw [← derivWithin_of_isOpen isOpen_Iio hx]
    exact hmono.derivWithin_nonneg
  have hzero : ∀ x < D.σ^2/2, deriv (deriv D.wall) x = 0 := by
    intro x hx
    have h1 : ∀ y < D.σ^2/2, deriv D.wall y = 0 := by
      intro y hy
      have : D.wall =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds hy] with z hz
        exact hw0 z hz.le
      rw [this.deriv_eq]
      simp
    have : deriv D.wall =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hx] with z hz
      exact h1 z hz
    rw [this.deriv_eq]
    simp
  refine ⟨?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · have h0 : wallK D ψ 0 = fun _ => 0 := by
        funext r
        simp [wallK, ψ.one 0 zero_le_one]
      rw [h0]
      exact contDiff_const
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hcut : ∀ t, A - 1/(M : ℝ) ≤ t → 1 - ψ.f (M*(A-t)) = 0 := by
      intro t ht
      have : (M : ℝ) * (A - t) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left (show A - t ≤ 1/(M : ℝ) by linarith) hM0.le
        rwa [mul_one_div_cancel hM0.ne'] at h
      rw [ψ.one _ this, sub_self]
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < A
    · have h1 : ContDiffAt ℝ (↑(⊤ : ℕ∞))
          (fun r => deriv (deriv D.wall) r * (1 - ψ.f (M*(A-r)))) x := by
        refine (hd2.contDiffAt (isOpen_Iio.mem_nhds hx)).mul (contDiffAt_const.sub ?_)
        exact ψ.smooth.contDiffAt.comp x
          (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hx] with r hr
      rw [wallK, ← hA, ite_eq_left hr]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : A - 1/(M : ℝ) < x :=
        lt_of_lt_of_le (sub_lt_self _ (one_div_pos.mpr hM0)) (not_lt.mp hx)
      filter_upwards [eventually_gt_nhds this] with r hr
      rw [wallK, ← hA]
      split_ifs
      · rw [hcut r hr.le, mul_zero]
      · rfl
  · rw [wallK, ← hA]
    split_ifs with h
    · exact mul_nonneg (hpos t h) (sub_nonneg.mpr (ψ.bounds _).2)
    · exact le_rfl
  · rw [wallK, ← hA]
    split_ifs
    · rw [hzero t (by linarith), zero_mul]
    · rfl
  · rw [wallK, ← hA, ite_eq_right (not_lt.mpr ht)]

/-- The smoothed site term of one wall index, centred at the pole: temperate growth, convexity
and a bounded second derivative. -/
theorem smoothedSite {d : ℕ} {tests : Tests} (ht : tests.Valid) {b : ℝ} (hb : 0 < b)
    (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2) (N : ℕ) :
    let φ : Amb d → ℝ := fun v => penExtension tests penCut (radialChord radial v 0) +
      wallApprox tests wallCut N (radialChord radial v 0) / b
    Function.HasTemperateGrowth φ ∧ ConvexOn ℝ univ φ ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ K := by
  intro φ
  have hζ : 0 < tests.ζ := ht.2.2.1
  have hs : 0 < tests.kpen * tests.δ := mul_pos ht.2.1 ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hσ : 0 < tests.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hp1, hp2, hp3, hp4⟩ := penK_profile tests penCut hζ hs
  obtain ⟨hw1, hw2, hw3, hw4⟩ := wallK_profile tests ht wallCut N
  set k : ℝ → ℝ := fun t => penK tests penCut t + wallK tests wallCut N t / b with hk
  have hprof : SiteProfile k (min (tests.kpen*tests.δ/2) (tests.σ^2/4))
      (max (tests.σ^2/4) (4*tests.σ^2)) := by
    refine ⟨hp1.add (hw1.div_const b), fun t => add_nonneg (hp2 t) (div_nonneg (hw2 t) hb.le),
      lt_min (by positivity) (by positivity), (min_le_right _ _).trans (le_max_left _ _),
      fun t h => ?_, fun t h => ?_⟩
    · simp [hk, hp3 t (h.trans (min_le_left _ _)), hw3 t (h.trans (min_le_right _ _))]
    · have h4 : 4*tests.σ^2 ≤ t := (le_max_right _ _).trans h
      simp [hk, hp4 t h4, hw4 t (le_trans (by nlinarith) h4)]
  have e : φ = fun v => secondPrim k (radN radial v) := by
    funext v
    have h1 : radialChord radial v 0 = radN radial v := by
      rw [DiskCovariance.radialChord_zero, radG_eq_radialG radial (norm_nonneg v)]
      rfl
    have h2 : ∀ s, wallApprox tests wallCut N s = secondPrim (wallK tests wallCut N) s :=
      fun _ => rfl
    change penExtension tests penCut (radialChord radial v 0) +
      wallApprox tests wallCut N (radialChord radial v 0) / b = _
    rw [h1, penExtension_eq_second hs, h2]
    unfold secondPrim
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun t _ => by
        simp only [hk]
        ring
    · exact ((continuous_const.sub continuous_id).mul hp1.continuous).intervalIntegrable _ _
    · exact (((continuous_const.sub continuous_id).mul hw1.continuous).div_const
        b).intervalIntegrable _ _
  rw [e]
  exact hprof.site radial

end SigmaModel.GluedCovariance
