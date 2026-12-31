module

public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The wall factor and the penalty as functions of half the squared chord, P2:L4902 (for
`CalCancelFirstDerivative`)

The residual wall is `ξ(r) = exp(-wall(r²/2))` below the cap and zero from the cap on. As a
function of `s = r²/2` it is smooth and decreasing, and its derivative lives where the chord is
between `σ` and `2σ`.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace SigmaModel.CalCancelFirstDerivative

open Compact

/-- The residual wall factor, read at `s = r²/2`. -/
@[expose] noncomputable def wallFactor (t : Tests) (s : ℝ) : ℝ :=
  if s < 2 * t.σ^2 then Real.exp (-t.wall s) else 0

theorem ξ_eq_wallFactor (t : Tests) (r : ℝ) : t.ξ r = wallFactor t (r^2/2) := rfl

theorem wallFactor_nonneg (t : Tests) (s : ℝ) : 0 ≤ wallFactor t s := by
  unfold wallFactor
  split
  · positivity
  · exact le_rfl

theorem contDiff_wallFactor {t : Tests} (ht : t.Valid) : ContDiff ℝ 1 (wallFactor t) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsm, -, -, -, a, ha, c₁, c₂, hcap⟩ := ht
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s < 2 * t.σ^2
  · have h : ContDiffAt ℝ 1 (fun u => Real.exp (-t.wall u)) s :=
      ((hsm.contDiffAt (isOpen_Iio.mem_nhds hs)).of_le (by exact_mod_cast le_top)).neg.exp
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
    exact ite_eq_left hu
  · have h : ContDiffAt ℝ 1 (fun u => expNegInvGlue (2 * t.σ^2 - u) *
        Real.exp (-(c₁*u + c₂))) s := by
      refine ContDiffAt.mul ?_ ?_
      · exact (expNegInvGlue.contDiff (n := 1)).contDiffAt.comp s
          (contDiffAt_const.sub contDiffAt_id)
      · exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).neg.exp
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (show a < s by linarith)] with u hu
    by_cases hu' : u < 2 * t.σ^2
    · have h0 : 0 < 2 * t.σ^2 - u := by linarith
      unfold wallFactor expNegInvGlue
      rw [ite_eq_left hu', ite_eq_right (not_le.2 h0), hcap u ⟨hu, hu'⟩, ← Real.exp_add]
      congr 1
      ring
    · unfold wallFactor
      rw [ite_eq_right hu', expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]

theorem antitone_wallFactor {t : Tests} (ht : t.Valid) : Antitone (wallFactor t) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := ht
  intro a b hab
  by_cases hb : b < 2 * t.σ^2
  · have ha : a < 2 * t.σ^2 := hab.trans_lt hb
    unfold wallFactor
    rw [ite_eq_left ha, ite_eq_left hb, Real.exp_le_exp, neg_le_neg_iff]
    exact hmono ha hb hab
  · have h : wallFactor t b = 0 := ite_eq_right hb
    rw [h]
    exact wallFactor_nonneg t a

theorem deriv_wallFactor_nonpos {t : Tests} (ht : t.Valid) (s : ℝ) :
    deriv (wallFactor t) s ≤ 0 := (antitone_wallFactor ht).deriv_nonpos

/-- Where the wall factor moves, the chord is between `σ` and `2σ`. -/
theorem of_deriv_wallFactor_ne_zero {t : Tests} (ht : t.Valid) {s : ℝ}
    (h : deriv (wallFactor t) s ≠ 0) : t.σ^2/2 ≤ s ∧ s ≤ 2 * t.σ^2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hσ, -, -, -, -, -, -, hzero, -⟩ := ht
  constructor
  · by_contra hc
    rw [not_le] at hc
    refine h ?_
    have he : wallFactor t =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [isOpen_Iio.mem_nhds hc] with u (hu : u < t.σ^2/2)
      have h1 : u < 2 * t.σ^2 := by nlinarith
      unfold wallFactor
      rw [ite_eq_left h1, hzero u hu.le, neg_zero, Real.exp_zero]
    rw [he.deriv_eq, deriv_const]
  · by_contra hc
    rw [not_le] at hc
    refine h ?_
    have he : wallFactor t =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hc] with u (hu : 2 * t.σ^2 < u)
      exact ite_eq_right (by linarith)
    rw [he.deriv_eq, deriv_const]

/-- The penalty, read at `s = r²/2`. -/
@[expose] noncomputable def penaltyAt (t : Tests) (w s : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..s, (growth (fun u => 1 - t.penProfile.f u) (v / w) - 1)

theorem B_eq_penaltyAt (t : Tests) (w r : ℝ) : t.B w r = penaltyAt t w (r^2/2) := rfl

private theorem continuous_growth_pen (f : PassProfile 1 2) :
    Continuous (growth (fun u => 1 - f.f u)) := by
  have hquot : Continuous (fun u : ℝ => (1 - f.f u) / u) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    by_cases hu : u = 0
    · subst u
      apply continuousAt_const (y := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [IsOpen.mem_nhds isOpen_Iio (show (0 : ℝ) ∈ Set.Iio 1 by norm_num)]
        with v hv
      rw [f.one v hv.le, sub_self, zero_div]
    · exact (continuousAt_const.sub f.smooth.continuous.continuousAt).div continuousAt_id hu
  unfold growth
  exact Real.continuous_exp.comp (continuous_const.mul (intervalIntegral.continuous_primitive
    (fun a b => hquot.intervalIntegrable a b) 0))

theorem hasDerivAt_penaltyAt (t : Tests) (w s : ℝ) :
    HasDerivAt (penaltyAt t w) (growth (fun u => 1 - t.penProfile.f u) (s / w) - 1) s := by
  have h : Continuous fun v => growth (fun u => 1 - t.penProfile.f u) (v / w) - 1 :=
    ((continuous_growth_pen t.penProfile).comp (continuous_id.div_const w)).sub continuous_const
  exact (h.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem contDiff_penaltyAt (t : Tests) (w : ℝ) : ContDiff ℝ 1 (penaltyAt t w) := by
  refine contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_penaltyAt t w s).differentiableAt, ?_⟩
  rw [show deriv (penaltyAt t w) = fun s => growth (fun u => 1 - t.penProfile.f u) (s / w) - 1
    from funext fun s => (hasDerivAt_penaltyAt t w s).deriv]
  exact ((continuous_growth_pen t.penProfile).comp (continuous_id.div_const w)).sub
    continuous_const

/-- The derivative of the penalty is bounded up to the cap. -/
theorem exists_deriv_penaltyAt_le (t : Tests) (w c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) c, |deriv (penaltyAt t w) s| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := c)).exists_bound_of_continuousOn
    ((contDiff_penaltyAt t w).continuous_deriv le_rfl).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun s hs => (hM s hs).trans (le_max_left _ _)⟩

end SigmaModel.CalCancelFirstDerivative
