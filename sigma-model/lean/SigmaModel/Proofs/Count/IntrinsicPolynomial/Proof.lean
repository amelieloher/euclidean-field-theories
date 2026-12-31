module

public import SigmaModel.Proofs.Count.IntrinsicPolynomial.ResponseBound
public import SigmaModel.Proofs.Count.IntrinsicPolynomial.Reading

/-!
# CountIntrinsicPolynomial (L2664–L2666, L6826–L6842, L6944)

For fixed positive strength, all higher-degree monomials have zero Hessian
at alignment. The unit subtraction cancels the lifted quadratic pairings,
leaving the exponentially vanishing centered-displacement error.
-/

public section

namespace SigmaModel

open Filter
open scoped Topology

theorem CountIntrinsicPolynomial.proof : CountIntrinsicPolynomial.Stmt := by
  intro n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  obtain ⟨c, B, hc, hB⟩ :=
    CountIntrinsicPolynomial.barePoly_response_bound ha turnCodes (by decide) b
  have hcast : Tendsto (fun w : ℕ => ((w + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hdecay : Tendsto (fun w : ℕ => -c * ((w + 3 : ℕ) : ℝ)) atTop atBot :=
    hcast.const_mul_atTop_of_neg (neg_neg_of_pos hc)
  have hlim : Tendsto (fun w : ℕ => B * Real.exp (-c * ((w + 3 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hdecay).const_mul B
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun w => abs_nonneg _) ?_ hlim
  apply Eventually.of_forall
  intro w
  rw [CountIntrinsicPolynomial.countMoment_polySum_eq_response h turnCodes ha hb hu]
  exact hB (w + 3) (by omega) n e v h

end SigmaModel
