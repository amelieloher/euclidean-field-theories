module

public import SigmaModel.Statements.Grad.Product
public import SigmaModel.Proofs.Obs.Trace.Variance

/-!
# u.grad.partialSums, p.grad.product/trace (P2:L3478–3481)
The corollary of `TraceVariance` of Paper 1 at k = 0.
-/

@[expose] public section

open SigmaModel.Grad

namespace SigmaModel

noncomputable section

/-- Spatial averages of the trace variance of Paper 1. -/
theorem GradTracePrefixes.proof : GradTracePrefixes.Stmt := by
  have h := TraceVariance.proof
  intro φ hφ F
  obtain ⟨L₀,h⟩ := h φ hφ F
  refine ⟨max L₀ 2,le_max_right _ _,fun L hL => ?_⟩
  obtain ⟨B,h⟩ := h L ((le_max_left _ _).trans hL)
  refine ⟨max B 1,lt_max_of_lt_right one_pos,?_⟩
  intro κ C hF hT J R _ hR hdvd m hm
  obtain ⟨w,rfl⟩ : L^m ∣ R := (pow_dvd_pow L hm).trans hdvd
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hR
      exact absurd hR (lt_irrefl _)
    · exact h0
  have h2 := (h κ C hF hT 0 m).2 w hw
  let Rr := L^m*w
  let a := (m:ℝ) * Real.log L / (2 * Real.pi)
  have hRr : (0:ℝ) < (Rr:ℝ)^2 := by have : 0 < Rr := hR; positivity
  have hcard : (∑ _x : Site Rr Rr, (1:ℝ)) = (Rr:ℝ)^2 := by
    simp [Fintype.card_prod, ZMod.card]; ring
  rw [← Finset.sum_div, Finset.sum_comm]
  have he : (∑ x : Site Rr Rr, ∑ j ∈ Finset.range m,
      torusPredVar (fun _ => ordinaryGrid φ L) C 0 j (Periods.square Rr Rr) x) / (Rr:ℝ)^2 - a =
      (∑ x : Site Rr Rr, (∑ j ∈ Finset.range m,
        torusPredVar (fun _ => ordinaryGrid φ L) C 0 j (Periods.square Rr Rr) x - a)) /
          (Rr:ℝ)^2 := by
    have ha : (∑ _x : Site Rr Rr, a) = a * (Rr:ℝ)^2 := by
      rw [← hcard, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_one _).symm
    rw [Finset.sum_sub_distrib, ha, sub_div, mul_div_assoc, div_self hRr.ne', mul_one]
  refine le_trans (le_of_eq (congrArg abs he)) ?_
  rw [abs_div, abs_of_pos hRr, div_le_iff₀ hRr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => (h2 x).trans (le_max_left B 1)).trans (le_of_eq ?_)
  rw [← hcard, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_one _).symm

end
end SigmaModel
