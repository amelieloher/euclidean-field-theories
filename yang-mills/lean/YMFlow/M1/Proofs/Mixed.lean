module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Mixed.Bound

public section

namespace YMFlow.M1.Mixed

/-- Statement 2.9 (Mixed derivatives): the three claims with the common constant
`C = j! · max(C₀, 1)^j`, where `C₀` bounds the derivatives of the logarithm of a product
(`LogProd`). -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.Mixed.Stmt N := by
  intro N hS j hj
  obtain ⟨⟨c₁, hc, hexp⟩, hlog⟩ := logFacts hS
  obtain ⟨C₀, hC₀, hlp⟩ := hlog j
  have hD1 : 1 ≤ max C₀ 1 := le_max_right _ _
  have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hpow : max C₀ 1 ≤ (max C₀ 1) ^ j := by
    simpa using pow_le_pow_right₀ hD1 hj
  have hCge : C₀ ≤ (j.factorial : ℝ) * (max C₀ 1) ^ j :=
    (le_max_left C₀ 1).trans (hpow.trans (le_mul_of_one_le_left (by positivity) hfac))
  refine ⟨(j.factorial : ℝ) * (max C₀ 1) ^ j, hC₀.trans_le hCge, ?_, ?_, ?_⟩
  · intro R _ _ X G hdep hCk es As hAs U M hM
    exact bound_aux hj hlp hc hexp X G hdep hCk es As hAs U M hM
  · intro R _ _ X G hdep hCk es As hAs hinj U
    exact distinct_aux X G hdep hCk es As hAs hinj U
  · intro k hk1 hkj Xs hXs
    obtain ⟨h1, h2, h3⟩ := hlp k hk1 hkj Xs hXs
    exact ⟨h1, h2, fun i hi => (h3 i hi).trans hCge⟩

end YMFlow.M1.Mixed
