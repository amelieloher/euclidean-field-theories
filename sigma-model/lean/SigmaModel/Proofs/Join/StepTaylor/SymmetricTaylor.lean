module

public import SigmaModel.Proofs.Tools.Laplace.Logarithm

/-!
# Uniform symmetric Taylor remainder
The compact-parameter argument in Lemma B
(replacing P2:L4162–4171), for JoinStepTaylor.
-/

public section

namespace SigmaModel.Tools

open Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem quadratic_remainder {F : P × ℝ → ℝ}
    (hF : ContDiff ℝ 3 F) {S : Set P} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ t ∈ Icc 0 δ,
      |F (p,t) - F (p,0) - t * deriv (fun w => F (p,w)) 0 -
        t ^ 2 / 2 * deriv (deriv (fun w => F (p,w))) 0| ≤ C * t ^ 3 := by
  obtain ⟨C, hC, hb⟩ := parameter_taylor_bound (r := 2) (by exact_mod_cast hF) hS hδ
  refine ⟨C, hC, fun p hp t ht => ?_⟩
  specialize hb p hp t ht
  norm_num [Finset.sum_range_succ, iteratedDeriv_succ', iteratedDeriv_one,
    Real.norm_eq_abs, smul_eq_mul] at hb
  rw [show F (p,t) - F (p,0) - t * deriv (fun w => F (p,w)) 0 -
      t ^ 2 / 2 * deriv (deriv (fun w => F (p,w))) 0 =
      F (p,t) - (F (p,0) + t * deriv (fun w => F (p,w)) 0 +
        (1 / 2 : ℝ) * t ^ 2 * deriv (deriv (fun w => F (p,w))) 0) by ring]
  exact hb.trans (div_le_self (mul_nonneg hC (pow_nonneg ht.1 3)) (by norm_num))

/-- Uniform cancellation of the linear terms in the symmetric quadratic expansion. -/
theorem symmetric_remainder {F : P × ℝ → ℝ} (hF : ContDiff ℝ 3 F)
    {S : Set P} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ t ∈ Icc 0 δ,
      |F (p,t) + F (p,-t) - 2 * F (p,0) -
        t ^ 2 * deriv (deriv (fun w => F (p,w))) 0| ≤ C * t ^ 3 := by
  let G : P × ℝ → ℝ := fun q => F (q.1, -q.2)
  have hG : ContDiff ℝ 3 G := hF.comp (by fun_prop)
  obtain ⟨A, hA, ha⟩ := quadratic_remainder hF hS hδ
  obtain ⟨B, hB, hb⟩ := quadratic_remainder hG hS hδ
  refine ⟨A + B, add_nonneg hA hB, fun p hp t ht => ?_⟩
  let f : ℝ → ℝ := fun w => F (p,w)
  have h1 : deriv (fun w => G (p,w)) 0 = -deriv f 0 := by
    simpa [G, f, iteratedDeriv_one] using iteratedDeriv_comp_neg 1 f 0
  have h2 : deriv (deriv (fun w => G (p,w))) 0 = deriv (deriv f) 0 := by
    simpa [G, f, iteratedDeriv_succ', iteratedDeriv_one] using iteratedDeriv_comp_neg 2 f 0
  have hb' := hb p hp t ht
  rw [h1, h2] at hb'
  have ha' := ha p hp t ht
  calc
    _ = |(F (p,t) - F (p,0) - t * deriv f 0 -
        t ^ 2 / 2 * deriv (deriv f) 0) +
        (G (p,t) - G (p,0) - t * (-deriv f 0) -
        t ^ 2 / 2 * deriv (deriv f) 0)| := by
          congr 1
          simp only [G, f, neg_zero]
          ring
    _ ≤ A * t ^ 3 + B * t ^ 3 := (abs_add_le _ _).trans (add_le_add ha' hb')
    _ = _ := by ring

end SigmaModel.Tools
