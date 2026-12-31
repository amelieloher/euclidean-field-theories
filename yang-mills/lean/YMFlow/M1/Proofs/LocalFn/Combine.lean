module

public import YMFlow.M1.Proofs.LocalFn.Asym

/-!
# LocalFn, helper: the final real-number combination of the four steps
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

theorem combine {cP κ T S0 a0 qc fG fG' gL d1 d2 d4 : ℝ} (hcP : 0 < cP) (hκ : 0 ≤ κ)
    (hS0 : a0 = cP * S0) (hqc : qc = cP * (κ * fG')) (hgL : gL = κ * fG)
    (h1 : |T - S0| ≤ d1) (h2 : |a0 - qc| ≤ d2) (h4 : |fG - fG'| ≤ d4) :
    |T - gL| ≤ d1 + cP⁻¹ * (d2 + cP * κ * d4) := by
  have hS : S0 - gL = cP⁻¹ * ((a0 - qc) + cP * κ * (fG' - fG)) := by
    rw [hS0, hqc, hgL]; field_simp; ring
  have h5 : |S0 - gL| ≤ cP⁻¹ * (d2 + cP * κ * d4) := by
    rw [hS, abs_mul, abs_of_pos (inv_pos.2 hcP)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hcP).le
    calc |(a0 - qc) + cP * κ * (fG' - fG)| ≤ |a0 - qc| + |cP * κ * (fG' - fG)| := abs_add_le _ _
      _ ≤ d2 + cP * κ * d4 := by
          refine add_le_add h2 ?_
          rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
  calc |T - gL| = |(T - S0) + (S0 - gL)| := by ring_nf
    _ ≤ |T - S0| + |S0 - gL| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h5

end YMFlow.M1.LocalFn
