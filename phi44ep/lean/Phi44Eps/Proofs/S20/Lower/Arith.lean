module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The number of blocks and the choice of `R`

Paper `paper/phi44eps.tex`, proof of Proposition 20.1. `pow_blocks_le`: with `J = ⌊K⁻¹ log(R/R_g)⌋` blocks, `(1-γK)^J ≤ C_{g,ε} R^{-γ}` (line 8772). `log_mobility_ge`: for `R = κ^{-1/(α+γ)}` the bound
`1/a(κ) ≤ C_{g,ε}(R^{-γ} + κR^α)` gives e.lower (line 8778).
-/

public section

namespace Phi44Eps.Proofs.LowerExponent

/-- The energy after `J` blocks (line 8772). -/
theorem pow_blocks_le {q γ K Rg R : ℝ} {J : ℕ} (hq : q = 1 - γ * K) (hq0 : 0 ≤ q) (hγ : 0 ≤ γ) (hRg : 0 < Rg) (hR : 0 < R) (hJ : Real.log (R / Rg) ≤ (J + 1) * K) :
    q ^ J ≤ Real.exp (γ * (K + Real.log Rg)) * R ^ (-γ) := by
  have h1 : q ≤ Real.exp (-(γ * K)) := by
    rw [hq, sub_eq_neg_add]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ hq0 h1 J).trans ?_
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hR, ← Real.exp_add]
  rw [Real.log_div hR.ne' hRg.ne'] at hJ
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left hJ hγ
  linarith

/-- The length `R = κ^{-1/(α+γ)}` (line 8778). -/
theorem log_mobility_ge {κ a L α γ A R : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hL : 0 < L) (hα : 0 < α) (hγ : 0 ≤ γ) (hA : 0 < A) (hR : 0 < R) (hκR : Real.log κ = -((α + γ) * Real.log R))
    (h1 : L ^ (-α) = κ * a) (h2 : a⁻¹ ≤ A * R ^ (-γ) + 4 * (κ * R ^ α)) : γ * Real.log L - Real.log (A + 4) * (1 + γ / α) ≤ Real.log a := by
  have e1 : -α * Real.log L = Real.log κ + Real.log a := by rw [← Real.log_rpow hL, h1, Real.log_mul hκ.ne' ha.ne']
  have e2 : κ * R ^ α = R ^ (-γ) := by
    rw [← Real.exp_log hκ, hκR, Real.rpow_def_of_pos hR, Real.rpow_def_of_pos hR, ← Real.exp_add]
    congr 1
    ring
  rw [e2, ← add_mul] at h2
  have h3 := Real.log_le_log (inv_pos.2 ha) h2
  rw [Real.log_inv, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hR _).ne', Real.log_rpow hR] at h3
  have h4 : Real.log L ≤ Real.log R + Real.log (A + 4) / α := by
    refine le_of_mul_le_mul_left ?_ hα
    rw [mul_add, mul_div_cancel₀ _ hα.ne']
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hγ
  have h6 : γ * (Real.log R + Real.log (A + 4) / α) = γ * Real.log R + Real.log (A + 4) * (γ / α) := by ring
  linarith

end Phi44Eps.Proofs.LowerExponent
