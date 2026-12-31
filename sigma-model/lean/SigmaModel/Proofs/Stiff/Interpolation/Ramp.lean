module

public import SigmaModel.Proofs.Stiff.Interpolation.PolyJets
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ConditionalInterpolation: second primitives
The penalty and the smoothed wall of P2:L2483–2486 and the radial function of
P2:L2479 are integrals of their second derivatives.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open MeasureTheory intervalIntegral Set
open scoped Topology

/-- First primitive from the origin. -/
@[expose] noncomputable def slope (η : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, η r

/-- Second primitive with vanishing value and slope at the origin. -/
@[expose] noncomputable def ramp (η : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, (s - r) * η r

variable {η : ℝ → ℝ}

theorem slope_hasDerivAt (hη : Continuous η) (s : ℝ) : HasDerivAt (slope η) (η s) s :=
  hη.integral_hasStrictDerivAt 0 s |>.hasDerivAt

theorem ramp_eq (hη : Continuous η) (s : ℝ) :
    ramp η s = s * slope η s - ∫ r in (0 : ℝ)..s, r * η r := by
  unfold ramp slope
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · simp only [sub_mul]
  · exact (hη.const_mul s).intervalIntegrable _ _
  · exact (continuous_id.mul hη).intervalIntegrable _ _

theorem ramp_hasDerivAt (hη : Continuous η) (s : ℝ) : HasDerivAt (ramp η) (slope η s) s := by
  have h1 := (hasDerivAt_id s).mul (slope_hasDerivAt hη s)
  have h2 : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, r * η r) (s * η s) s :=
    ((continuous_id.mul hη).integral_hasStrictDerivAt 0 s).hasDerivAt
  have h := h1.sub h2
  simp only [one_mul, id_eq, add_sub_cancel_right] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  exact ramp_eq hη u

theorem deriv_ramp (hη : Continuous η) : deriv (ramp η) = slope η :=
  funext fun s => (ramp_hasDerivAt hη s).deriv

theorem deriv_slope (hη : Continuous η) : deriv (slope η) = η :=
  funext fun s => (slope_hasDerivAt hη s).deriv

theorem slope_smooth (hη : ContDiff ℝ (⊤ : ℕ∞) η) : ContDiff ℝ (⊤ : ℕ∞) (slope η) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun s => (slope_hasDerivAt hη.continuous s).differentiableAt, ?_⟩
  rw [deriv_slope hη.continuous]
  exact hη

theorem ramp_smooth (hη : ContDiff ℝ (⊤ : ℕ∞) η) : ContDiff ℝ (⊤ : ℕ∞) (ramp η) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun s => (ramp_hasDerivAt hη.continuous s).differentiableAt, ?_⟩
  rw [deriv_ramp hη.continuous]
  exact slope_smooth hη

/-- If `f` and `f'` vanish at zero, then `f` is the second primitive of `f''`. -/
theorem ramp_eq_of_derivs {f f' : ℝ → ℝ} {s : ℝ}
    (hf : ∀ r ∈ uIcc 0 s, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ uIcc 0 s, HasDerivAt f' (η r) r)
    (hη : ContinuousOn η (uIcc 0 s)) (h0 : f 0 = 0) (h1 : f' 0 = 0) : ramp η s = f s := by
  have hcont : ContinuousOn f' (uIcc 0 s) := fun r hr => (hf' r hr).continuousAt.continuousWithinAt
  have hd : ∀ r ∈ uIcc 0 s,
      HasDerivAt (fun r => (s - r) * f' r + f r) ((s - r) * η r) r := by
    intro r hr
    have h := (((hasDerivAt_id r).const_sub s).mul (hf' r hr)).add (hf r hr)
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hi : IntervalIntegrable (fun r => (s - r) * η r) volume 0 s :=
    ((continuousOn_const.sub continuousOn_id).mul hη).intervalIntegrable
  unfold ramp
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  simp [h0, h1]

/-- A smooth nonnegative second derivative supported in `[c, S]` with `c > 0`. -/
structure Hump (η : ℝ → ℝ) (c S : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) η
  nonneg : ∀ r, 0 ≤ η r
  pos : 0 < c
  low : ∀ r < c, η r = 0
  high : ∀ r, S < r → η r = 0

namespace Hump

variable {c S : ℝ}

theorem intervalIntegrable (h : Hump η c S) (a b : ℝ) : IntervalIntegrable η volume a b :=
  h.smooth.continuous.intervalIntegrable _ _

theorem slope_low (h : Hump η c S) {s : ℝ} (hs : s ≤ 0) : slope η s = 0 := by
  refine integral_zero_ae (Filter.Eventually.of_forall fun r hr => h.low r ?_)
  rw [uIoc_of_ge hs] at hr
  exact hr.2.trans_lt h.pos

theorem monotone_slope (h : Hump η c S) : Monotone (slope η) :=
  monotone_of_deriv_nonneg (fun s => (slope_hasDerivAt h.smooth.continuous s).differentiableAt)
    fun s => by rw [deriv_slope h.smooth.continuous]; exact h.nonneg s

theorem slope_nonneg (h : Hump η c S) (s : ℝ) : 0 ≤ slope η s := by
  rcases le_total s 0 with hs | hs
  · rw [h.slope_low hs]
  · rw [← h.slope_low (le_refl (0 : ℝ))]
    exact h.monotone_slope hs

theorem slope_const (h : Hump η c S) {s : ℝ} (hs : S ≤ s) : slope η s = slope η S := by
  have he : slope η s - slope η S = ∫ r in S..s, η r :=
    integral_interval_sub_left (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)
  have h0 : ∫ r in S..s, η r = 0 := by
    refine integral_zero_ae (Filter.Eventually.of_forall fun r hr => h.high r ?_)
    rw [uIoc_of_le hs] at hr
    exact hr.1
  linarith

theorem slope_le (h : Hump η c S) (s : ℝ) : slope η s ≤ slope η S := by
  rcases le_total s S with hs | hs
  · exact h.monotone_slope hs
  · rw [h.slope_const hs]

theorem monotone_ramp (h : Hump η c S) : Monotone (ramp η) :=
  monotone_of_deriv_nonneg (fun s => (ramp_hasDerivAt h.smooth.continuous s).differentiableAt)
    fun s => by rw [deriv_ramp h.smooth.continuous]; exact h.slope_nonneg s

theorem convex_ramp (h : Hump η c S) : ConvexOn ℝ univ (ramp η) :=
  Monotone.convexOn_univ_of_deriv
    (fun s => (ramp_hasDerivAt h.smooth.continuous s).differentiableAt)
    (by rw [deriv_ramp h.smooth.continuous]; exact h.monotone_slope)

theorem ramp_low (h : Hump η c S) {s : ℝ} (hs : s ≤ 0) : ramp η s = 0 := by
  refine integral_zero_ae (Filter.Eventually.of_forall fun r hr => ?_)
  rw [uIoc_of_ge hs] at hr
  rw [h.low r (hr.2.trans_lt h.pos), mul_zero]

theorem ramp_nonneg (h : Hump η c S) (s : ℝ) : 0 ≤ ramp η s := by
  rcases le_total s 0 with hs | hs
  · rw [h.ramp_low hs]
  · rw [← h.ramp_low (le_refl (0 : ℝ))]
    exact h.monotone_ramp hs

/-- Convexity with vanishing value at zero. -/
theorem ramp_le_mul (h : Hump η c S) (s : ℝ) : ramp η s ≤ slope η s * s := by
  have hη := h.smooth.continuous
  rcases le_total s 0 with hs | hs
  · rw [h.ramp_low hs, h.slope_low hs, zero_mul]
  rw [ramp_eq hη]
  have : 0 ≤ ∫ r in (0 : ℝ)..s, r * η r :=
    integral_nonneg hs fun r hr => mul_nonneg hr.1 (h.nonneg r)
  linarith [mul_comm s (slope η s)]

theorem polyJets (h : Hump η c S) : PolyJets (ramp η) := by
  have hη := h.smooth.continuous
  refine ⟨ramp_smooth h.smooth, fun n => ?_⟩
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  match n with
  | 0 =>
    refine ⟨slope η S, 1, h.slope_nonneg _, fun s => ?_⟩
    rw [iteratedDeriv_zero, Real.norm_of_nonneg (h.ramp_nonneg s), pow_one]
    refine (h.ramp_le_mul s).trans ?_
    refine (mul_le_mul_of_nonneg_left (le_abs_self s) (h.slope_nonneg s)).trans ?_
    exact mul_le_mul (h.slope_le s) (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
      (h.slope_nonneg _)
  | 1 =>
    refine ⟨slope η S, 0, h.slope_nonneg _, fun s => ?_⟩
    rw [iteratedDeriv_one, deriv_ramp hη, Real.norm_of_nonneg (h.slope_nonneg s), pow_zero,
      mul_one]
    exact h.slope_le s
  | n + 2 =>
    have he : iteratedDeriv (n + 2) (ramp η) = iteratedDeriv n η := by
      rw [iteratedDeriv_succ', deriv_ramp hη, iteratedDeriv_succ', deriv_slope hη]
    have hsupp : HasCompactSupport η := by
      refine HasCompactSupport.intro (isCompact_Icc (a := c) (b := S)) fun r hr => ?_
      rcases lt_or_ge r c with h1 | h1
      · exact h.low r h1
      · exact h.high r (lt_of_not_ge fun h2 => hr ⟨h1, h2⟩)
    have hcs : HasCompactSupport (iteratedDeriv n η) := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (hsupp.iteratedFDeriv n).comp_left (map_zero _)
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous
      (h.smooth.continuous_iteratedDeriv n (by exact_mod_cast le_top))
    refine ⟨C, 0, (norm_nonneg _).trans (hC 0), fun s => ?_⟩
    rw [he, pow_zero, mul_one]
    exact hC s

end Hump

end SigmaModel.ConditionalInterpolation
