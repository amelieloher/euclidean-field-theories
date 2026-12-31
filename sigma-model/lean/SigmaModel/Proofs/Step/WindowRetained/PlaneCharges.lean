module

public import SigmaModel.Proofs.Step.LowExpansion.PlaneInputs
public import SigmaModel.Proofs.Exp.PolynomialTerms.Coefficients

/-! The coefficient charge and its tail use the common uniform rate,
LowWindowRetainedBound, L2028–L2060. -/

public section

namespace SigmaModel.WindowRetained

open LowExpansionAux ExpPolynomialTerms

/-- A single positive rate and bound suffice for all five families. -/
theorem plane_coef_bound {n : ℕ} {X : StepData} {K : ℝ}
    (P : PlaneInputs n X K) (hK : 1 ≤ K) :
    CoefBound X.poly (fun _ _ => K⁻¹) K :=
  fun p hp => ⟨inv_pos.mpr (zero_lt_one.trans_le hK), P.family p hp⟩

theorem plane_charge_bound {n : ℕ} {X : StepData} {K : ℝ}
    (P : PlaneInputs n X K) (hK : 1 ≤ K) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    Summable (charge X.poly p) ∧ ∑' r, charge X.poly p r ≤ Real.exp 1 * K := by
  have hc := plane_coef_bound P hK
  have hm := mass_bound hc p hp
  have hs := charge_summable hc p hp
  refine ⟨hs,?_⟩
  have hle (r : Fin p.2 → Site 0 0 × Site 0 0) :
      charge X.poly p r ≤ mass X.poly p K⁻¹ r := by
    unfold mass
    exact le_mul_of_one_le_right (charge_nonneg _ _ _) (Real.one_le_exp (by positivity))
  refine (hs.tsum_le_tsum hle hm.1).trans (hm.2.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hK)
  exact Real.exp_le_exp.mpr (inv_le_one_of_one_le₀ hK)

end SigmaModel.WindowRetained
