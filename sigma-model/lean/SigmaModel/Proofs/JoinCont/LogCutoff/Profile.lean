module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The smoothed ramp profile of `JoinContLogCutoff`, P2:L4158–4219

The profile in the logarithmic radius `ρ`: it rises from `0` to `1` on `[R - L, R]`,
is `1` on `[R, R + 1]`, and falls to `0` on `[R + 1, R + 1 + L]`.
The weight `2T / (1 + T g²)` is the derivative of `2√T arctan (√T g)` in `g`, which gives
the radial integral of the weighted cost by the fundamental theorem of calculus.
-/

public section

open Filter Topology

namespace SigmaModel.JoinContLogCutoff

noncomputable section

/-- The rising ramp. -/
def rise (R L ρ : ℝ) : ℝ := Real.smoothTransition ((ρ - (R - L)) / L)

/-- The falling ramp. -/
def fall (R L ρ : ℝ) : ℝ := Real.smoothTransition ((R + 1 + L - ρ) / L)

/-- The profile in the logarithmic radius. -/
def ramp (R L ρ : ℝ) : ℝ := rise R L ρ * fall R L ρ

theorem contDiff_rise (R L : ℝ) {n : ℕ∞} : ContDiff ℝ n (rise R L) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem contDiff_fall (R L : ℝ) {n : ℕ∞} : ContDiff ℝ n (fall R L) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem contDiff_ramp (R L : ℝ) {n : ℕ∞} : ContDiff ℝ n (ramp R L) :=
  (contDiff_rise R L).mul (contDiff_fall R L)

theorem ramp_mem (R L ρ : ℝ) : ramp R L ρ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem rise_zero {R L ρ : ℝ} (hL : 0 < L) (h : ρ ≤ R - L) : rise R L ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)

theorem rise_one {R L ρ : ℝ} (hL : 0 < L) (h : R ≤ ρ) : rise R L ρ = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hL).mpr (by linarith))

theorem fall_zero {R L ρ : ℝ} (hL : 0 < L) (h : R + 1 + L ≤ ρ) : fall R L ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)

theorem fall_one {R L ρ : ℝ} (hL : 0 < L) (h : ρ ≤ R + 1) : fall R L ρ = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hL).mpr (by linarith))

theorem ramp_eq_zero {R L ρ : ℝ} (hL : 0 < L) (h : ρ ≤ R - L ∨ R + 1 + L ≤ ρ) :
    ramp R L ρ = 0 := by
  rcases h with h | h
  · rw [ramp, rise_zero hL h, zero_mul]
  · rw [ramp, fall_zero hL h, mul_zero]

theorem ramp_eq_one {R L ρ : ℝ} (hL : 0 < L) (h : R ≤ ρ) (h' : ρ ≤ R + 1) :
    ramp R L ρ = 1 := by
  rw [ramp, rise_one hL h, fall_one hL h', one_mul]

theorem deriv_rise (R L ρ : ℝ) :
    deriv (rise R L) ρ = deriv Real.smoothTransition ((ρ - (R - L)) / L) / L := by
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((ρ - (R - L)) / L)) ((ρ - (R - L)) / L) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h := hs.comp ρ (((hasDerivAt_id ρ).sub_const (R - L)).div_const L)
  rw [mul_one_div] at h
  exact h.deriv

theorem deriv_fall (R L ρ : ℝ) :
    deriv (fall R L) ρ = -(deriv Real.smoothTransition ((R + 1 + L - ρ) / L) / L) := by
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((R + 1 + L - ρ) / L)) ((R + 1 + L - ρ) / L) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h := hs.comp ρ (((hasDerivAt_id ρ).const_sub (R + 1 + L)).div_const L)
  rw [neg_div, mul_neg, mul_one_div] at h
  exact h.deriv

/-- The weight majorizing the time weight. -/
@[expose] def weight (T v : ℝ) : ℝ := 2 * T / (1 + T * v ^ 2)

theorem weight_nonneg {T : ℝ} (hT : 0 ≤ T) (v : ℝ) : 0 ≤ weight T v := by
  unfold weight
  positivity

/-- Primitive of the weight along a function `f`. -/
theorem hasDerivAt_arctan_weight {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => 2 * √T * Real.arctan (√T * f y)) (f' * weight T (f x)) x := by
  have h := ((hf.const_mul (√T)).arctan).const_mul (2 * √T)
  convert h using 1
  have hs : √T ^ 2 = T := Real.sq_sqrt hT
  have he : (√T * f x) ^ 2 = T * f x ^ 2 := by rw [mul_pow, hs]
  rw [he, weight]
  field_simp
  rw [hs]

/-- The weighted squared slope of the profile, split between the two ramps. -/
theorem ramp_cost_le {R L M T : ℝ} (hL : 0 < L)
    (hM : ∀ u, |deriv Real.smoothTransition u| ≤ M) (hT : 0 ≤ T) (ρ : ℝ) :
    deriv (ramp R L) ρ ^ 2 * weight T (ramp R L ρ) ≤
      M / L * (deriv (rise R L) ρ * weight T (rise R L ρ) -
        deriv (fall R L) ρ * weight T (fall R L ρ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmono : ∀ u, 0 ≤ deriv Real.smoothTransition u := fun u =>
    Real.smoothTransition.monotone.deriv_nonneg
  have hle : ∀ u, deriv Real.smoothTransition u / L ≤ M / L := fun u =>
    div_le_div_of_nonneg_right ((le_abs_self _).trans (hM u)) hL.le
  have hr0 : 0 ≤ deriv (rise R L) ρ := by
    rw [deriv_rise]
    exact div_nonneg (hmono _) hL.le
  have hr1 : deriv (rise R L) ρ ≤ M / L := by
    rw [deriv_rise]
    exact hle _
  have hf0 : 0 ≤ -deriv (fall R L) ρ := by
    rw [deriv_fall, neg_neg]
    exact div_nonneg (hmono _) hL.le
  have hf1 : -deriv (fall R L) ρ ≤ M / L := by
    rw [deriv_fall, neg_neg]
    exact hle _
  have key : ∀ s v : ℝ, 0 ≤ s → s ≤ M / L → s ^ 2 * weight T v ≤ M / L * (s * weight T v) := by
    intro s v hs hs'
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hs' (mul_nonneg hs (weight_nonneg hT _))
  have hMD : 0 ≤ M / L := div_nonneg hM0 hL.le
  have hA := mul_nonneg hr0 (weight_nonneg hT (rise R L ρ))
  have hB := mul_nonneg hf0 (weight_nonneg hT (fall R L ρ))
  rw [neg_mul] at hB
  rcases lt_or_ge ρ (R + 1 / 2) with h | h
  · have he : ramp R L =ᶠ[𝓝 ρ] rise R L :=
      (eventually_lt_nhds (show ρ < R + 1 by linarith)).mono fun y hy => by
        rw [ramp, fall_one hL hy.le, mul_one]
    rw [he.deriv_eq, he.self_of_nhds]
    refine (key _ _ hr0 hr1).trans (mul_le_mul_of_nonneg_left ?_ hMD)
    linarith
  · have he : ramp R L =ᶠ[𝓝 ρ] fall R L :=
      (eventually_gt_nhds (show R < ρ by linarith)).mono fun y hy => by
        rw [ramp, rise_one hL hy.le, one_mul]
    rw [he.deriv_eq, he.self_of_nhds, ← neg_sq]
    refine (key _ _ hf0 hf1).trans (mul_le_mul_of_nonneg_left ?_ hMD)
    rw [neg_mul]
    linarith

/-- The radial integral of the weighted cost, in the radius variable. -/
theorem integral_ramp_cost_le {R L M T q : ℝ} (hL : 0 < L)
    (hM : ∀ u, |deriv Real.smoothTransition u| ≤ M) (hT : 0 ≤ T)
    (hp : 0 ≤ R - L) (hq : R + 1 + L ≤ q) :
    ∫ s in (1 : ℝ)..Real.exp q,
        deriv (ramp R L) (Real.log s) ^ 2 * weight T (ramp R L (Real.log s)) / s ≤
      M / L * (2 * Real.pi * √T) := by
  have hq0 : 0 ≤ q := by linarith
  have h1 : (1 : ℝ) ≤ Real.exp q := Real.one_le_exp hq0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let P : ℝ → ℝ := fun ρ => M / L *
    (2 * √T * Real.arctan (√T * rise R L ρ) - 2 * √T * Real.arctan (√T * fall R L ρ))
  let P' : ℝ → ℝ := fun ρ => M / L *
    (deriv (rise R L) ρ * weight T (rise R L ρ) -
      deriv (fall R L) ρ * weight T (fall R L ρ))
  have hP (ρ : ℝ) : HasDerivAt P (P' ρ) ρ :=
    ((hasDerivAt_arctan_weight hT
        ((contDiff_rise R L (n := 1)).differentiable one_ne_zero ρ).hasDerivAt).sub
      (hasDerivAt_arctan_weight hT
        ((contDiff_fall R L (n := 1)).differentiable one_ne_zero ρ).hasDerivAt)).const_mul _
  have hw : Continuous (weight T) := by
    unfold weight
    exact continuous_const.div (by fun_prop) fun v => by positivity
  have hP' : Continuous P' := by
    have hr := (contDiff_rise R L (n := 1)).continuous_deriv le_rfl
    have hf := (contDiff_fall R L (n := 1)).continuous_deriv le_rfl
    have hr' := (contDiff_rise R L (n := 1)).continuous
    have hf' := (contDiff_fall R L (n := 1)).continuous
    exact continuous_const.mul ((hr.mul (hw.comp hr')).sub (hf.mul (hw.comp hf')))
  have hg : Continuous fun ρ => deriv (ramp R L) ρ ^ 2 * weight T (ramp R L ρ) :=
    (((contDiff_ramp R L (n := 1)).continuous_deriv le_rfl).pow 2).mul
      (hw.comp (contDiff_ramp R L (n := 1)).continuous)
  have hpos : ∀ s ∈ Set.uIcc (1 : ℝ) (Real.exp q), s ≠ 0 := by
    intro s hs
    rw [Set.uIcc_of_le h1] at hs
    exact (zero_lt_one.trans_le hs.1).ne'
  have hlog : ContinuousOn Real.log (Set.uIcc (1 : ℝ) (Real.exp q)) :=
    Real.continuousOn_log.mono fun s hs => hpos s hs
  have hi₁ : IntervalIntegrable
      (fun s => deriv (ramp R L) (Real.log s) ^ 2 * weight T (ramp R L (Real.log s)) / s)
      MeasureTheory.volume 1 (Real.exp q) :=
    ((hg.comp_continuousOn hlog).div continuousOn_id hpos).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun s => P' (Real.log s) / s)
      MeasureTheory.volume 1 (Real.exp q) :=
    ((hP'.comp_continuousOn hlog).div continuousOn_id hpos).intervalIntegrable
  have hftc : ∫ s in (1 : ℝ)..Real.exp q, P' (Real.log s) / s =
      P (Real.log (Real.exp q)) - P (Real.log 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => P (Real.log s))
      (fun s hs => ?_) hi₂
    rw [div_eq_mul_inv]
    exact (hP (Real.log s)).comp s (Real.hasDerivAt_log (hpos s hs))
  have hend : P (Real.log (Real.exp q)) - P (Real.log 1) =
      M / L * (4 * √T * Real.arctan (√T)) := by
    have a₁ : rise R L q = 1 := rise_one hL (by linarith)
    have a₂ : fall R L q = 0 := fall_zero hL hq
    have a₃ : rise R L 0 = 0 := rise_zero hL hp
    have a₄ : fall R L 0 = 1 := fall_one hL (by linarith)
    simp only [P, Real.log_exp, Real.log_one, a₁, a₂, a₃, a₄, mul_one, mul_zero,
      Real.arctan_zero]
    ring
  calc
    _ ≤ ∫ s in (1 : ℝ)..Real.exp q, P' (Real.log s) / s := by
      refine intervalIntegral.integral_mono_on h1 hi₁ hi₂ fun s hs => ?_
      exact div_le_div_of_nonneg_right (ramp_cost_le hL hM hT _) (zero_le_one.trans hs.1)
    _ = M / L * (4 * √T * Real.arctan (√T)) := by rw [hftc, hend]
    _ ≤ M / L * (2 * Real.pi * √T) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM0 hL.le)
      have h := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (√T)).le
        (show 0 ≤ 4 * √T by positivity)
      linarith

end

end SigmaModel.JoinContLogCutoff
