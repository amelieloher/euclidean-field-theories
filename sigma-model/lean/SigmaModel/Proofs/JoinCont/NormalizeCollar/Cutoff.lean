module

public import SigmaModel.Statements.JoinCont.MeanAssembly
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The logarithmic cutoff for `JoinContNormalizeCollar` (C2, P2:L4217–4219) -/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.JoinContNormalizeCollar

noncomputable section

/-- A scalar cutoff supported in the interval of radius one half. -/
def beta (y : ℝ) : ℝ := Real.smoothTransition (2 - 8 * y ^ 2)

theorem beta_mem (y : ℝ) : beta y ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem beta_zero {y : ℝ} (hy : 1 / 2 ≤ |y|) : beta y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs y, sq_nonneg (|y| - 1 / 2)]

theorem beta_one {y : ℝ} (hy : |y| ≤ 1 / 4) : beta y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [sq_abs y, mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hy)]

theorem beta_smooth : ContDiff ℝ 2 beta :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem beta_deriv_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ y, |deriv beta y| ≤ M := by
  have hc := beta_smooth.continuous_deriv (by norm_num)
  have hI : IsCompact (Icc (-(1 / 2 : ℝ)) (1 / 2)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hI.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 1, le_max_right _ _, fun y => ?_⟩
  by_cases hy : |y| ≤ 1 / 2
  · exact (hM y (abs_le.mp hy)).trans (le_max_left _ _)
  · have he : beta =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      (continuousAt_const.eventually_lt continuous_abs.continuousAt (lt_of_not_ge hy)).mono
        fun _ hz => beta_zero hz.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

/-- The scalar cutoff expressed on the plane, with value zero at the origin. -/
def cutoff (ρ s : ℝ) (x : E2) : ℝ :=
  if x = 0 then 0 else beta ((Real.log ‖x‖ - ρ) / s)

theorem cutoff_mem (ρ s : ℝ) (x : E2) : cutoff ρ s x ∈ Icc 0 1 := by
  by_cases hx : x = 0
  · simp [cutoff, hx]
  · simpa [cutoff, hx] using beta_mem ((Real.log ‖x‖ - ρ) / s)

theorem cutoff_zero_inner {ρ s : ℝ} (hs : 0 < s) {x : E2}
    (hx : ‖x‖ ≤ Real.exp (ρ - s / 2)) : cutoff ρ s x = 0 := by
  by_cases h0 : x = 0
  · simp [cutoff, h0]
  rw [cutoff, ite_eq_right h0]
  have h := Real.log_le_log (norm_pos_iff.mpr h0) hx
  rw [Real.log_exp] at h
  have he : (Real.log ‖x‖ - ρ) / s ≤ -(1 / 2) := (div_le_iff₀ hs).2 (by linarith)
  exact beta_zero (by simpa only [neg_neg] using (neg_le_neg he).trans (neg_le_abs _))

theorem cutoff_zero_outer {ρ s : ℝ} (hs : 0 < s) {x : E2}
    (hx : Real.exp (ρ + s / 2) ≤ ‖x‖) : cutoff ρ s x = 0 := by
  have hp := (Real.exp_pos _).trans_le hx
  rw [cutoff, ite_eq_right (norm_pos_iff.mp hp)]
  have h := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at h
  exact beta_zero ((le_div_iff₀ hs).mpr (by linarith) |>.trans (le_abs_self _))

theorem cutoff_polar (ρ s u θ : ℝ) :
    cutoff ρ s (joinPolar u θ) = beta ((u - ρ) / s) := by
  have hn : joinPolar u θ ≠ 0 := norm_pos_iff.mp (by
    rw [JoinContMean.polar_norm]
    positivity)
  rw [cutoff, ite_eq_right hn, JoinContMean.polar_norm, Real.log_exp]

theorem cutoff_smooth {ρ s : ℝ} (hs : 0 < s) : ContDiff ℝ 2 (cutoff ρ s) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.continuousAt (x := (0 : E2))).eventually_lt
      continuousAt_const (by simpa using Real.exp_pos (ρ - s / 2))] with y hy
    exact cutoff_zero_inner hs hy.le
  · have hl : ContDiffAt ℝ 2 (fun y : E2 => Real.log ‖y‖) x :=
      (contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
    have hcomp : ContDiffAt ℝ 2 (fun y : E2 => beta ((Real.log ‖y‖ - ρ) / s)) x :=
      beta_smooth.contDiffAt.comp x ((hl.sub contDiffAt_const).div_const s)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set E2)ᶜ from hx)]
      with y hy
    exact ite_eq_right hy

end

end SigmaModel.JoinContNormalizeCollar

