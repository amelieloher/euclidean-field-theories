module

public import Phi44.Defs.S8a.Growth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Growth of smooth regular energy differences

The finite-dimensional Gaussian pairings at paper lines 3726–3731
require exponential growth bounds for the energy and its derivatives.
-/

public section

open scoped ContDiff

namespace Phi44.Proofs.Cum

private theorem exp_growth_from_derivative {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} (hF : Differentiable ℝ F) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (h : ∀ x, ‖fderiv ℝ F x‖ ≤ K * Real.exp (a * ‖x‖)) (x : E) :
    ‖F x‖ ≤ (‖F 0‖ + K) * Real.exp ((a + 1) * ‖x‖) := by
  have hdiff : ‖F x - F 0‖ ≤ (K * Real.exp (a * ‖x‖)) * ‖x‖ := by
    have hh := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hF z)
      (fun z hz => (h z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) ha)) hK))
      (x := (0 : E)) (y := x)
      (Metric.mem_closedBall_self (norm_nonneg x)) (Metric.mem_closedBall.mpr (by simp))
    simpa only [sub_zero] using hh
  have hx : ‖x‖ ≤ Real.exp ‖x‖ := by linarith only [Real.add_one_le_exp ‖x‖]
  calc
    ‖F x‖ = ‖(F x - F 0) + F 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F x - F 0‖ + ‖F 0‖ := norm_add_le _ _
    _ ≤ (K * Real.exp (a * ‖x‖)) * Real.exp ‖x‖ + ‖F 0‖ :=
      add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hx (by positivity))) le_rfl
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add, show (a + 1) * ‖x‖ = a * ‖x‖ + ‖x‖ by ring,
        add_mul, add_comm (‖F 0‖ * _)]
      exact add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_exp (add_nonneg (mul_nonneg ha (norm_nonneg _)) (norm_nonneg _))))

/-- Smoothness and a bounded Hessian give exponential growth at orders
zero and one. Bounded higher derivatives give order-by-order growth. -/
theorem energy_expGrowth {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ H)
    (hBound : ∀ k ≥ 2, ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ k H x‖ ≤ K) :
    HasExpGrowthDerivs H := by
  obtain ⟨B, hB⟩ := hBound 2 le_rfl
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ 1 H) :=
    hH.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top 1)
  have hderiv (x : TorusField N) : ‖fderiv ℝ H x‖ ≤
      (‖iteratedFDeriv ℝ 1 H 0‖ + B) * Real.exp ‖x‖ := by
    have h := exp_growth_from_derivative hdiff hB₀ (a := 0) le_rfl
      (fun z => by simpa only [norm_fderiv_iteratedFDeriv, zero_mul, Real.exp_zero, mul_one]
        using (hB z)) x
    simpa only [norm_iteratedFDeriv_one, zero_add, one_mul] using h
  refine ⟨hH, fun k => ?_⟩
  rcases k with _ | k
  · refine ⟨‖H 0‖ + (‖iteratedFDeriv ℝ 1 H 0‖ + B), 2, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    simpa only [one_mul, one_add_one_eq_two] using
      (exp_growth_from_derivative (hH.differentiable (by simp)) (a := 1)
        (add_nonneg (norm_nonneg _) hB₀) zero_le_one
        (fun z => by simpa only [one_mul] using hderiv z) x)
  rcases k with _ | k
  · exact ⟨‖iteratedFDeriv ℝ 1 H 0‖ + B, 1, fun x => by
      change ‖iteratedFDeriv ℝ 1 H x‖ ≤ (‖iteratedFDeriv ℝ 1 H 0‖ + B) * Real.exp (1 * ‖x‖)
      rw [norm_iteratedFDeriv_one, one_mul]
      exact hderiv x⟩
  · obtain ⟨K, hK⟩ := hBound (k + 2) (by omega)
    exact ⟨K, 0, fun x => by simpa only [zero_mul, Real.exp_zero, mul_one] using hK x⟩

end Phi44.Proofs.Cum
