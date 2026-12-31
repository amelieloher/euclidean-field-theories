module

public import SigmaModel.Proofs.Step.WindowRetained.PowerBudget
public import Mathlib.Tactic.Ring

/-! Power bookkeeping for the finite quadratic-energy readouts,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

/-- The normalized-mean bound is a fixed polynomial in the inner field budget. -/
theorem energy_input_power {T R C : ℝ} {p : ℕ} (hT : 10 ≤ T)
    (hR : 0 ≤ R) (hRP : R ≤ T ^ p) (hC : 0 ≤ C) (hCT : C ≤ T) :
    3 * R + C * R ^ 17 ≤ T ^ (17 * p + 2) := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 ≤ T := by linarith
  have hR' : R ≤ T ^ (17 * p + 1) := hRP.trans
    (pow_le_pow_right₀ hT₁ (by omega))
  have hC' : C * R ^ 17 ≤ T ^ (17 * p + 1) := by
    have h := power_budget_mul hT₀ hC (pow_nonneg hR _) (i := 1) (j := p * 17)
      (by simpa using hCT) (power_budget_pow hR hRP 17)
    rw [show 17 * p + 1 = 1 + p * 17 by omega]
    exact h
  calc
    _ ≤ 4 * T ^ (17 * p + 1) := by nlinarith only [hR',hC']
    _ ≤ T ^ (17 * p + 2) := by
      calc
        _ ≤ T * T ^ (17 * p + 1) := mul_le_mul_of_nonneg_right (by linarith)
          (pow_nonneg hT₀ _)
        _ = _ := by rw [mul_comm, ← pow_succ]

/-- The finite root and carried row sums cost at most five further powers
of the common bound for entries and cardinalities. -/
theorem energy_vector_power {T S K I J : ℝ} {p : ℕ} (hT : 10 ≤ T)
    (hS : 0 ≤ S) (hSP : S ≤ T ^ p) (hK : 0 ≤ K) (hKT : K ≤ T)
    (_hI : 0 ≤ I) (hIT : I ≤ T) (hJ : 0 ≤ J) (hJT : J ≤ T) :
    S + (1 + I) * K * S + (1 + J) * K * S +
      (2 * J) * K * ((1 + J) * K * S) ≤ T ^ (p + 5) := by
  have hT₀ : 0 ≤ T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have hT₂ : 1 ≤ T ^ 4 := one_le_pow₀ hT₁
  have hT₄ : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT₁ (by norm_num)
  have hs₁ : S ≤ T ^ 4 * S := le_mul_of_one_le_left hS hT₂
  have hs₂ : 2 * T ^ 2 * S ≤ 2 * T ^ 4 * S := by gcongr
  calc
    _ ≤ S + (2 * T) * T * S + (2 * T) * T * S +
        (2 * T) * T * ((2 * T) * T * S) := by gcongr <;> linarith
    _ = S + 2 * (2 * T ^ 2 * S) + 4 * T ^ 4 * S := by ring
    _ ≤ 9 * T ^ 4 * S := by nlinarith only [hs₁,hs₂]
    _ ≤ T ^ 5 * S := by
      calc
        _ ≤ T * T ^ 4 * S := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hT₀ 4)) hS
        _ = _ := by rw [mul_comm T (T ^ 4), ← pow_succ]
    _ ≤ T ^ (p + 5) := by
      rw [pow_add, mul_comm (T ^ p)]
      exact mul_le_mul_of_nonneg_left hSP (pow_nonneg hT₀ _)

end SigmaModel.WindowRetained
