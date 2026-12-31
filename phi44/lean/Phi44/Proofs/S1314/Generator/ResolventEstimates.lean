module

public import Phi44.Statements.S1314.Generator

/-! Continuity and change of shift for the closed-form resolvent. -/

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace Phi44.Proofs.Generator

variable {μ : Measure Field} {s : ℝ} {F U F' U' : L2 μ}

/-- The form identity is linear in its solution and source. -/
public theorem grad_resolvent_sub (h : IsGradResolvent μ s F U)
    (h' : IsGradResolvent μ s F' U') : IsGradResolvent μ s (F - F') (U - U') := by
  obtain ⟨V, hV, he⟩ := h
  obtain ⟨V', hV', he'⟩ := h'
  refine ⟨V - V', (gradGraph μ).sub_mem hV hV', fun W Wv hW => ?_⟩
  simp only [inner_sub_right]
  linarith only [he W Wv hW, he' W Wv hW]

/-- The nonnegative form gives the resolvent bound at positive shift. -/
public theorem grad_resolvent_norm_bound (hs : 0 < s) (h : IsGradResolvent μ s F U) :
    ‖U‖ ≤ ‖F‖ / s := by
  obtain ⟨V, hV, he⟩ := h
  have hh := he U V hV
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  have hC := real_inner_le_norm U F
  by_cases h0 : ‖U‖ = 0
  · rw [h0]
    positivity
  have hpos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg _) (fun he => h0 he.symm)
  apply (le_div_iff₀ hs).2
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [hh, hC, sq_nonneg ‖V‖]

/-- Rewriting the positive shift changes only the source term. -/
public theorem grad_resolvent_at_one (h : IsGradResolvent μ s F U) :
    IsGradResolvent μ 1 (F + (1 - s) • U) U := by
  obtain ⟨V, hV, he⟩ := h
  refine ⟨V, hV, fun W Wv hW => ?_⟩
  rw [inner_add_right, real_inner_smul_right, one_mul]
  linarith only [he W Wv hW]

end Phi44.Proofs.Generator
