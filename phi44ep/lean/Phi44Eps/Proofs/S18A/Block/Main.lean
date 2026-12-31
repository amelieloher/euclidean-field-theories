module

public import Phi44Eps.Statements.S17.Induction
public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S18A.Block.LowerRate
import Phi44Eps.Proofs.S18A.Block.Rates
import Phi44Eps.Proofs.S18A.Block.UpperRate

/-!
# The cost of a block

Paper `paper/phi44eps.tex`, Proposition 18.1 (lines 7596–7716): if `S_{r,K}(ω) ∈ [1/16,1/8]`, then `log (N_R/N_r) = -αK - log ω + O(1 + log (1+K))`.

`blockCost_of` takes the two results of Section 17 on which the proof rests as hypotheses. The upper bound of `ω` is `exists_upper_rate`, the lower bound `exists_lower_rate`.
-/

public section

open Filter

namespace Phi44Eps.Proofs

/-- The two bounds of `ω` in logarithms (line 7715). -/
private theorem BlockCostProof.log_scalar {C D D' K a N N' ω : ℝ} (hC : 0 < C) (hD : 1 ≤ D) (hD' : 1 ≤ D') (hK : 0 ≤ K) (hN : 0 < N) (hN' : 0 < N') (hω : 0 < ω) (h1 : ω ≤ D * (1 + K) * (Real.exp (-a) * (N / N')))
    (h2 : Real.exp (-a) * (N / N') ≤ D' * (1 + K) ^ 13 * ω) : |Real.log (N' / N) + a + Real.log ω| ≤ C + D + D' + 13 + (C + D + D' + 13) * Real.log (1 + K) := by
  have hX : 0 < Real.exp (-a) * (N / N') := by positivity
  have hX' : Real.log (Real.exp (-a) * (N / N')) = -a - Real.log (N' / N) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, ← inv_div N' N, Real.log_inv]
    ring
  have hK1 : 0 < 1 + K := by linarith
  have a1 := Real.log_le_log hω h1
  have a2 := Real.log_le_log hX h2
  rw [Real.log_mul (by positivity) hX.ne', Real.log_mul (by positivity) hK1.ne', hX'] at a1
  rw [hX', Real.log_mul (by positivity) hω.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow] at a2
  push_cast at a2
  have a3 := Real.log_le_sub_one_of_pos (by linarith : 0 < D)
  have a4 := Real.log_le_sub_one_of_pos (by linarith : 0 < D')
  have a5 : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have a6 : 0 ≤ (C + D + D') * Real.log (1 + K) := by positivity
  have a7 : 0 ≤ (C + (D - 1) + D') * Real.log (1 + K) := mul_nonneg (by linarith) a5
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition 18.1** (the cost of a block), from Corollary 17.4 and the lower junction at every rate. -/
theorem blockCost_of (h1 : Phi44Eps.CostInverseMobility.Stmt) (h2 : Phi44Eps.LowerJunctionEveryRate.Stmt) : Phi44Eps.BlockCost.Stmt := by
  intro K₀
  obtain ⟨c₁, c₅, A, hc, hc', hc5, hA, H⟩ := BlockCostProof.exists_inputs h1 h2 K₀
  filter_upwards [H] with k H
  filter_upwards [H] with Λ H
  obtain ⟨C, hC, r₀, H⟩ := H
  by_cases hAC : A ≤ C
  swap
  · refine ⟨C, hC, r₀, fun Rs hRs => ?_⟩
    obtain ⟨ε₀, hε₀, H⟩ := H Rs hRs
    exact ⟨ε₀, hε₀, fun M Rmax hM => absurd (H M Rmax hM).le hAC⟩
  obtain ⟨D, hD, -, HD⟩ := BlockCostProof.exists_upper_rate (c₅ := c₅) hc hc' hA hAC
  obtain ⟨D', hD', HD'⟩ := BlockCostProof.exists_lower_rate hc hc' hc5 hA hAC
  refine ⟨C + D + D' + 13, by linarith, r₀, fun Rs hRs => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H Rs hRs
  refine ⟨ε₀, hε₀, fun M Rmax hM r K ω hr hK hR hω hS => ?_⟩
  have I := H M Rmax hM
  have hr0 : 0 < r := by linarith [I.obs.adm.s₀_pos]
  have hK0 : 0 ≤ K := by linarith
  have hrR : r ≤ r * Real.exp K := le_mul_of_one_le_right hr0.le (Real.one_le_exp hK0)
  have hCR : C * (r * Real.exp K) ≤ Rmax := (mul_le_mul_of_nonneg_right (by linarith) (hr0.le.trans hrR)).trans hR
  obtain ⟨n1, n2, -⟩ := I.cost_facts hr hrR hCR
  obtain ⟨n3, n4, -⟩ := I.cost_facts (hr.trans hrR) le_rfl hCR
  refine ⟨⟨(ENNReal.toReal_pos_iff.1 n2).1, n1.lt_top⟩, ⟨(ENNReal.toReal_pos_iff.1 n4).1, n3.lt_top⟩, ?_⟩
  exact BlockCostProof.log_scalar hC hD hD' hK0 n2 n4 hω (HD M Rmax r K ω I hr (by linarith) hCR hω hS.2) (HD' M Rmax r K ω I hr (by linarith) hCR hω hS)

end Phi44Eps.Proofs
