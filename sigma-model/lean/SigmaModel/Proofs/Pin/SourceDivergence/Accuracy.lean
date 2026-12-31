module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! PinSourceDivergence, L4454–L4457. The strength cost of the physical
derivative and the finite label sums is absorbed by increasing the requested
joint-divergence accuracy before fixing the lift order. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

theorem accuracy_budget (b a KJ KU KC Ci Co I O : ℝ) (E : ℕ)
    (hb : 1 ≤ b) (hJ : 0 ≤ KJ) (hU : 0 ≤ KU) (hC : 0 ≤ KC)
    (hCo : 0 ≤ Co)
    (hI : I ≤ Ci*b) (hO : O ≤ Co*b) :
    let M := a + E + 8
    2*(I*(KU*b^E)+1)*(2*KJ*b^(-M)*(KC*b)) + 2*O*(2*KJ*b^(-M)) ≤
      (4*KJ*(KC*(Ci*KU+1)+Co))*b^(-a-6) := by
  intro M
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hbase : I*(KU*b^E)+1 ≤ (Ci*KU+1)*b^(E+1) := by
    calc
      _ ≤ (Ci*b)*(KU*b^E)+1 := by gcongr
      _ ≤ (Ci*b)*(KU*b^E)+b^(E+1) := by gcongr; exact one_le_pow₀ hb
      _ = _ := by rw [pow_succ]; ring
  have he : b^(E+1) * b^(-M) * b = b^(-a-6) := by
    calc
      _ = b^((E+1 : ℕ):ℝ) * b^(-M) * b^(1:ℝ) := by rw [Real.rpow_natCast, Real.rpow_one]
      _ = b^(((E+1 : ℕ):ℝ) + -M + 1) := by rw [Real.rpow_add hb', Real.rpow_add hb']
      _ = _ := by
        congr 1
        dsimp [M]
        push_cast
        ring
  have he' : b * b^(-M) ≤ b^(-a-6) := by
    calc
      _ = b^(1:ℝ) * b^(-M) := by rw [Real.rpow_one]
      _ = b^(1 + -M) := by rw [Real.rpow_add hb']
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hb
        dsimp [M]
        linarith [Nat.cast_nonneg (α := ℝ) E]
  calc
    _ ≤ 2*((Ci*KU+1)*b^(E+1))*(2*KJ*b^(-M)*(KC*b)) +
        2*(Co*b)*(2*KJ*b^(-M)) := by gcongr
    _ = 4*KJ*KC*(Ci*KU+1)*(b^(E+1)*b^(-M)*b) +
        4*KJ*Co*(b*b^(-M)) := by ring
    _ ≤ (4*KJ*(KC*(Ci*KU+1)+Co))*b^(-a-6) := by
      rw [he]
      have h := mul_le_mul_of_nonneg_left he' (show 0 ≤ 4*KJ*Co by positivity)
      linarith

end SigmaModel.PinSourceDivergenceProof

