module

public import Phi44Eps.Statements.S8.CouplingSize
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integration of the equation of the inverse coupling

Paper `paper/phi44eps.tex`, lines 2608–2618: if `c ≤ R ∂_R u + ε u ≤ C` on `[r,R]`, then `u(R)` lies between `e^{-εT} u(r) + c (1 - e^{-εT})/ε` and the same number with `C`, where `T = log(R/r)`.
-/

public section

open Set

namespace Phi44Eps.Proofs.CouplingSize

/-- `t ↦ e^{εt}` is the derivative of `t ↦ e^{εt} (1 - e^{-εt})/ε`, also for `ε = 0`. -/
private theorem hasDerivAt_exp_mul_growth (ε t : ℝ) : HasDerivAt (fun t => Real.exp (ε * t) * inverseCouplingGrowth ε t) (Real.exp (ε * t)) t := by
  by_cases h : ε = 0
  · subst h
    simpa [inverseCouplingGrowth] using hasDerivAt_id' t
  · have h1 : (fun t => Real.exp (ε * t) * inverseCouplingGrowth ε t) = fun t => (Real.exp (ε * t) - 1) / ε := by
      funext s
      rw [inverseCouplingGrowth, ite_eq_right h, mul_div_assoc', mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1]
    have h2 : HasDerivAt (fun s : ℝ => ε * s) ε t := by simpa using (hasDerivAt_id t).const_mul ε
    simpa [h] using (h2.exp.sub_const 1).div_const ε

theorem growth_zero (ε : ℝ) : inverseCouplingGrowth ε 0 = 0 := by simp [inverseCouplingGrowth]

/-- The lower bound, in the variable `t = log R`. -/
private theorem le_of_drift {w w' : ℝ → ℝ} {ε c T : ℝ} (hT : 0 ≤ T) (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (w' t) t) (hc : ∀ t ∈ Icc 0 T, c ≤ w' t + ε * w t) :
    Real.exp (-(ε * T)) * w 0 + c * inverseCouplingGrowth ε T ≤ w T := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => Real.exp (ε * t) * w t - c * (Real.exp (ε * t) * inverseCouplingGrowth ε t))
      (Real.exp (ε * t) * (w' t + ε * w t - c)) t := by
    intro t ht
    have h2 : HasDerivAt (fun s : ℝ => ε * s) ε t := by simpa using (hasDerivAt_id t).const_mul ε
    exact ((h2.exp.mul (hw t ht)).sub ((hasDerivAt_exp_mul_growth ε t).const_mul c)).congr_deriv (by ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [(hd t (interior_subset ht)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hc t (interior_subset ht)))
  have h := hm (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, Real.exp_zero, one_mul, growth_zero, sub_zero] at h
  have hE : Real.exp (-(ε * T)) * Real.exp (ε * T) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(ε * T))).le
  have h4 : Real.exp (-(ε * T)) * (Real.exp (ε * T) * w T - c * (Real.exp (ε * T) * inverseCouplingGrowth ε T)) = w T - c * inverseCouplingGrowth ε T := by
    linear_combination (w T - c * inverseCouplingGrowth ε T) * hE
  linarith only [h3, h4]

/-- **Integration of (e.crit.ginveq)** from `r` to `R`, with `T = log(R/r)`. -/
theorem integrate {u : ℝ → ℝ} {ε c C r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (hu : ∀ S ∈ Icc r R, DifferentiableAt ℝ u S)
    (hc : ∀ S ∈ Icc r R, c ≤ S * deriv u S + ε * u S ∧ S * deriv u S + ε * u S ≤ C) :
    Real.exp (-(ε * Real.log (R / r))) * u r + c * inverseCouplingGrowth ε (Real.log (R / r)) ≤ u R ∧
    u R ≤ Real.exp (-(ε * Real.log (R / r))) * u r + C * inverseCouplingGrowth ε (Real.log (R / r)) := by
  have hT : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).2 hR)
  have hRr : r * Real.exp (Real.log (R / r)) = R := by rw [Real.exp_log (div_pos (hr.trans_le hR) hr), mul_div_cancel₀ _ hr.ne']
  have hmem : ∀ t ∈ Icc 0 (Real.log (R / r)), r * Real.exp t ∈ Icc r R := fun t ht =>
    ⟨le_mul_of_one_le_right hr.le (Real.one_le_exp ht.1), (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht.2) hr.le).trans_eq hRr⟩
  have hd : ∀ t ∈ Icc 0 (Real.log (R / r)), HasDerivAt (fun t => u (r * Real.exp t)) (r * Real.exp t * deriv u (r * Real.exp t)) t := fun t ht =>
    ((hu _ (hmem t ht)).hasDerivAt.comp t ((Real.hasDerivAt_exp t).const_mul r)).congr_deriv (mul_comm _ _)
  have h1 := le_of_drift (ε := ε) (c := c) hT hd fun t ht => (hc _ (hmem t ht)).1
  have h2 := le_of_drift (ε := ε) (c := -C) hT (fun t ht => (hd t ht).neg) fun t ht => by
    have := (hc _ (hmem t ht)).2
    simp only [Pi.neg_apply]
    linarith only [this]
  simp only [Pi.neg_apply, Real.exp_zero, mul_one, hRr] at h1 h2
  exact ⟨h1, by linarith only [h2]⟩

/-- `(1 - e^{-εT})/ε ≤ 1/ε`. -/
theorem growth_le {ε T : ℝ} (hε : 0 < ε) : inverseCouplingGrowth ε T ≤ 1 / ε := by
  rw [inverseCouplingGrowth, ite_eq_right hε.ne']
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hε.le

/-- `(1 - e^{-εT})/ε ≥ T/(1+εT)`. -/
private theorem le_growth {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) : T / (1 + ε * T) ≤ inverseCouplingGrowth ε T := by
  rcases hε.eq_or_lt with rfl | h
  · simp [inverseCouplingGrowth]
  · have h0 : 0 < 1 + ε * T := by positivity
    have h1 : Real.exp (-(ε * T)) ≤ (1 + ε * T)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ h0 (by linarith only [Real.add_one_le_exp (ε * T)])
    rw [inverseCouplingGrowth, ite_eq_right h.ne', le_div_iff₀ h]
    have h2 : T / (1 + ε * T) * ε = 1 - (1 + ε * T)⁻¹ := by field_simp; ring
    linarith only [h1, h2]

/-- `e^{-εT} + (1 - e^{-εT})/ε ≥ 1/(3 max(ε, 1/(1+T)))`: the last sentence of line 2617. -/
theorem inv_max_le {ε T : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hT : 0 ≤ T) :
    (3 * max ε (1 / (1 + T)))⁻¹ ≤ Real.exp (-(ε * T)) + inverseCouplingGrowth ε T := by
  have hD : 1 / (1 + T) ≤ max ε (1 / (1 + T)) := le_max_right _ _
  have hD' : ε ≤ max ε (1 / (1 + T)) := le_max_left _ _
  generalize max ε (1 / (1 + T)) = D at hD hD'
  have hT1 : 0 < 1 + T := by positivity
  have hD0 : 0 < D := (by positivity : 0 < 1 / (1 + T)).trans_le hD
  have hD1 : 1 ≤ D * (1 + T) := (div_le_iff₀ hT1).1 hD
  rcases le_total 1 T with h | h
  · have h1 : (3 * D)⁻¹ ≤ T / (1 + ε * T) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : ε * T ≤ D * T := mul_le_mul_of_nonneg_right hD' hT
      have h3 : D * 1 ≤ D * T := mul_le_mul_of_nonneg_left h hD0.le
      linarith only [h2, h3, hD1]
    linarith only [h1, le_growth hε hT, Real.exp_pos (-(ε * T))]
  · have h1 : D * T ≤ D * 1 := mul_le_mul_of_nonneg_left h hD0.le
    have h2 : (3 * D)⁻¹ ≤ 9 / 10 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith only [h1, hD1]
    have h3 : ε * T ≤ 1 / 10 * 1 := mul_le_mul hε1 h hT (by norm_num)
    linarith only [h2, h3, Real.add_one_le_exp (-(ε * T)), inverseCouplingGrowth_nonneg hε hT]

end Phi44Eps.Proofs.CouplingSize
