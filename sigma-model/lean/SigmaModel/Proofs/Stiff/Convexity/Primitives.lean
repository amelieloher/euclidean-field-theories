module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Twice primitives of smooth densities

The radial extension, the penalty and the wall of P2:L2476–2487 are all given by
`∫₀ʳ (r-t) k(t) dt`. Here are their derivatives, their shape for a compactly supported
nonnegative density on the positive half line, and their temperate growth.
-/

public section

namespace SigmaModel.ConditionalConvexity

open MeasureTheory Set intervalIntegral


/-- The primitive from zero. -/
@[expose] noncomputable def prim (k : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, k t

/-- The twice primitive from zero, in the form used by the definitions. -/
@[expose] noncomputable def twicePrim (k : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, (r - t) * k t

theorem hasDerivAt_prim {k : ℝ → ℝ} (hk : Continuous k) (r : ℝ) :
    HasDerivAt (prim k) (k r) r :=
  (hk.integral_hasStrictDerivAt 0 r).hasDerivAt

theorem twicePrim_eq {k : ℝ → ℝ} (hk : Continuous k) (r : ℝ) :
    twicePrim k r = r * prim k r - prim (fun t => t * k t) r := by
  unfold twicePrim prim
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun t _ => by ring
  · exact (continuous_const.mul hk).intervalIntegrable _ _
  · exact (continuous_id.mul hk).intervalIntegrable _ _

theorem hasDerivAt_twicePrim {k : ℝ → ℝ} (hk : Continuous k) (r : ℝ) :
    HasDerivAt (twicePrim k) (prim k r) r := by
  have h : HasDerivAt (fun r => r * prim k r - prim (fun t => t * k t) r)
      (1 * prim k r + r * k r - r * k r) r :=
    ((hasDerivAt_id r).mul (hasDerivAt_prim hk r)).sub
      (hasDerivAt_prim (k := fun t => t * k t) (continuous_id.mul hk) r)
  rw [show (1 * prim k r + r * k r - r * k r) = prim k r by ring] at h
  exact h.congr_of_eventuallyEq (.of_forall fun s => twicePrim_eq hk s)

theorem contDiff_prim {k : ℝ → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) :
    ContDiff ℝ (⊤ : ℕ∞) (prim k) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (hasDerivAt_prim hk.continuous r).differentiableAt, ?_⟩
  rwa [show deriv (prim k) = k from funext fun r => (hasDerivAt_prim hk.continuous r).deriv]

theorem contDiff_twicePrim {k : ℝ → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) :
    ContDiff ℝ (⊤ : ℕ∞) (twicePrim k) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (hasDerivAt_twicePrim hk.continuous r).differentiableAt, ?_⟩
  rw [show deriv (twicePrim k) = prim k from
    funext fun r => (hasDerivAt_twicePrim hk.continuous r).deriv]
  exact contDiff_prim hk

theorem twicePrim_add {k l : ℝ → ℝ} (hk : Continuous k) (hl : Continuous l) (r c : ℝ) :
    twicePrim k r + twicePrim l r / c = twicePrim (fun t => k t + l t / c) r := by
  unfold twicePrim
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add]
  · exact intervalIntegral.integral_congr fun t _ => by ring
  · exact ((continuous_const.sub continuous_id).mul hk).intervalIntegrable _ _
  · exact (((continuous_const.sub continuous_id).mul hl).div_const c).intervalIntegrable _ _

/-- A smooth nonnegative density supported in `[s₀, s₁]` with `0 < s₀`. -/
structure Density (k : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) k
  nonneg : ∀ t, 0 ≤ k t
  pos : 0 < s₀
  le : s₀ ≤ s₁
  low : ∀ t ≤ s₀, k t = 0
  high : ∀ t, s₁ ≤ t → k t = 0

namespace Density

variable {k : ℝ → ℝ} {s₀ s₁ : ℝ}

theorem prim_low (h : Density k s₀ s₁) {r : ℝ} (hr : r ≤ s₀) : prim k r = 0 := by
  unfold prim
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    exact h.low t (ht.2.trans (max_le h.pos.le hr))

theorem prim_monotone (h : Density k s₀ s₁) : Monotone (prim k) := by
  refine monotone_of_deriv_nonneg
    (fun r => (hasDerivAt_prim h.smooth.continuous r).differentiableAt) fun r => ?_
  rw [(hasDerivAt_prim h.smooth.continuous r).deriv]
  exact h.nonneg r

theorem prim_nonneg (h : Density k s₀ s₁) (r : ℝ) : 0 ≤ prim k r := by
  rcases le_total r s₀ with hr | hr
  · exact (h.prim_low hr).ge
  · exact (h.prim_low le_rfl).ge.trans (h.prim_monotone hr)

theorem prim_high (h : Density k s₀ s₁) {r : ℝ} (hr : s₁ ≤ r) : prim k r = prim k s₁ := by
  have hi : ∀ a b, IntervalIntegrable k volume a b :=
    fun a b => h.smooth.continuous.intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 s₁) (hi s₁ r)
  have h2 : (∫ t in s₁..r, k t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hr] at ht
      exact h.high t ht.1
  unfold prim
  rw [← h1, h2, add_zero]

theorem twice_low (h : Density k s₀ s₁) {r : ℝ} (hr : r ≤ s₀) : twicePrim k r = 0 := by
  unfold twicePrim
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    change (r - t) * k t = 0
    rw [h.low t (ht.2.trans (max_le h.pos.le hr)), mul_zero]

theorem twice_monotone (h : Density k s₀ s₁) : Monotone (twicePrim k) := by
  refine monotone_of_deriv_nonneg
    (fun r => (hasDerivAt_twicePrim h.smooth.continuous r).differentiableAt) fun r => ?_
  rw [(hasDerivAt_twicePrim h.smooth.continuous r).deriv]
  exact h.prim_nonneg r

theorem twice_convex (h : Density k s₀ s₁) : ConvexOn ℝ univ (twicePrim k) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun r => (hasDerivAt_twicePrim h.smooth.continuous r).differentiableAt) ?_
  rw [show deriv (twicePrim k) = prim k from
    funext fun r => (hasDerivAt_twicePrim h.smooth.continuous r).deriv]
  exact h.prim_monotone

/-- Beyond the support the twice primitive is affine. -/
theorem twice_high (h : Density k s₀ s₁) {r : ℝ} (hr : s₁ ≤ r) :
    twicePrim k r = prim k s₁ * r - prim (fun t => t * k t) s₁ := by
  have h' : Density (fun t => t * k t) s₀ s₁ :=
    { smooth := ContDiff.mul contDiff_id h.smooth
      nonneg := fun t => by
        rcases le_total t s₀ with ht | ht
        · simp [h.low t ht]
        · exact mul_nonneg (h.pos.le.trans ht) (h.nonneg t)
      pos := h.pos
      le := h.le
      low := fun t ht => by simp [h.low t ht]
      high := fun t ht => by simp [h.high t ht] }
  rw [twicePrim_eq h.smooth.continuous, h.prim_high hr, h'.prim_high hr, mul_comm]

theorem abs_prim_le (h : Density k s₀ s₁) (r : ℝ) : ‖prim k r‖ ≤ prim k s₁ := by
  rw [Real.norm_of_nonneg (h.prim_nonneg r)]
  rcases le_total r s₁ with hr | hr
  · exact h.prim_monotone hr
  · exact (h.prim_high hr).le

theorem compactSupport (h : Density k s₀ s₁) : HasCompactSupport k := by
  refine HasCompactSupport.intro (isCompact_Icc (a := s₀) (b := s₁)) fun t ht => ?_
  rcases le_total t s₀ with h0 | h0
  · exact h.low t h0
  · exact h.high t (le_of_not_ge fun h1 => ht ⟨h0, h1⟩)

theorem temperate (h : Density k s₀ s₁) : Function.HasTemperateGrowth (twicePrim k) := by
  have hprim : Function.HasTemperateGrowth (prim k) := by
    have hk : Function.HasTemperateGrowth k := h.compactSupport.hasTemperateGrowth h.smooth
    refine Function.HasTemperateGrowth.of_fderiv ?_
      (fun r => (hasDerivAt_prim h.smooth.continuous r).differentiableAt)
      (k := 0) (C := prim k s₁) (fun r => by simpa using h.abs_prim_le r)
    have he : fderiv ℝ (prim k) =
        fun r => ContinuousLinearMap.toSpanSingletonCLE (k r) := by
      funext r
      exact (hasDerivAt_prim h.smooth.continuous r).hasFDerivAt.fderiv
    rw [he]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
      (E := ℝ)).toContinuousLinearMap.hasTemperateGrowth.comp hk
  refine Function.HasTemperateGrowth.of_fderiv ?_
    (fun r => (hasDerivAt_twicePrim h.smooth.continuous r).differentiableAt)
    (k := 1) (C := prim k s₁) (fun r => ?_)
  · have he : fderiv ℝ (twicePrim k) =
        fun r => ContinuousLinearMap.toSpanSingletonCLE (prim k r) := by
      funext r
      exact (hasDerivAt_twicePrim h.smooth.continuous r).hasFDerivAt.fderiv
    rw [he]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
      (E := ℝ)).toContinuousLinearMap.hasTemperateGrowth.comp hprim
  · have hb : ∀ x ∈ (univ : Set ℝ), ‖deriv (twicePrim k) x‖ ≤ prim k s₁ := fun x _ => by
      rw [(hasDerivAt_twicePrim h.smooth.continuous x).deriv]
      exact h.abs_prim_le x
    have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hasDerivAt_twicePrim h.smooth.continuous x).differentiableAt) hb
      (mem_univ 0) (mem_univ r)
    rw [h.twice_low h.pos.le, sub_zero, sub_zero] at hm
    rw [pow_one]
    exact hm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      ((norm_nonneg _).trans (h.abs_prim_le 0)))

end Density

end SigmaModel.ConditionalConvexity
