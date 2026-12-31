module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The area term Taylor polynomial in the short log density (L1916, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Filter
open scoped Topology

noncomputable def halfLog (x : ℝ) : ℝ := -(Real.log (1 - x)) / 2

noncomputable def halfLogPoly (x : ℝ) : ℝ := x / 2 + x ^ 2 / 4 + x ^ 3 / 6

private theorem halfLog_deriv (x : ℝ) (hx : x ≠ 1) :
    HasDerivAt halfLog ((1 - x)⁻¹ / 2) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log (sub_ne_zero.mpr hx.symm)
  have h' := h.neg.div_const 2
  convert h' using 1
  · funext t
    simp [halfLog]
  · simp [Pi.sub_apply, div_eq_mul_inv]

private theorem halfLog_second (x : ℝ) (hx : x ≠ 1) :
    HasDerivAt (fun x : ℝ => (1 - x)⁻¹ / 2) ((1 - x)⁻¹ ^ 2 / 2) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).inv
    (sub_ne_zero.mpr hx.symm)
  convert h.div_const 2 using 1
  · rfl
  · simp [inv_pow, div_eq_mul_inv]

private theorem halfLog_third :
    HasDerivAt (fun x : ℝ => (1 - x)⁻¹ ^ 2 / 2) 1 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).inv (by norm_num)
  convert (h.pow 2).div_const 2 using 1
  · rfl
  · change (1 : ℝ) = 2 * (1 - 0)⁻¹ ^ (2 - 1) * (-(0 - 1) / (1 - 0) ^ 2) / 2
    norm_num

private theorem halfLog_coeff (j : ℕ) (hj : j < 4) :
    iteratedDeriv j halfLog 0 = if j = 0 then 0 else ((j - 1).factorial : ℝ) / 2 := by
  have heq : deriv halfLog =ᶠ[𝓝 0] fun x => (1 - x)⁻¹ / 2 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (halfLog_deriv x hx.ne).deriv
  have heq' : deriv (fun x : ℝ => (1 - x)⁻¹ / 2) =ᶠ[𝓝 0]
      fun x => (1 - x)⁻¹ ^ 2 / 2 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (halfLog_second x hx.ne).deriv
  interval_cases j
  · simp [halfLog]
  · rw [iteratedDeriv_one, heq.eq_of_nhds]
    norm_num
  · rw [iteratedDeriv_succ', heq.iteratedDeriv_eq, iteratedDeriv_one, heq'.eq_of_nhds]
    norm_num
  · rw [iteratedDeriv_succ', heq.iteratedDeriv_eq, iteratedDeriv_succ',
      heq'.iteratedDeriv_eq, iteratedDeriv_one, halfLog_third.deriv]
    norm_num

/-- The half-log has a smooth fourth-order factor after subtracting the cubic polynomial. -/
theorem halfLog_cubic_remainder :
    ∃ R : ℝ → ℝ, ContDiffAt ℝ ⊤ R 0 ∧
      ∀ t, halfLog t - halfLogPoly t = t ^ 4 * R t := by
  have h : AnalyticAt ℝ halfLog 0 := by
    unfold halfLog
    have hs : AnalyticAt ℝ (fun t : ℝ => Real.log (1 - t)) 0 :=
      (by fun_prop : AnalyticAt ℝ (fun t : ℝ => 1 - t) 0).log (by norm_num)
    exact hs.neg.div_const
  obtain ⟨R, hR, he⟩ := h.exists_eq_sum_add_pow_mul 4
  refine ⟨R, hR.contDiffAt, fun t => ?_⟩
  rw [he t]
  simp [Finset.sum_range_succ, halfLog_coeff, halfLogPoly, smul_eq_mul]
  ring

end SigmaModel.LowExpansionAux

