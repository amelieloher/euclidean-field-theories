module

public import Phi44.Defs.P1.Block

/-!
# Background: the number `I` of line 155 is finite and positive
-/

@[expose] public section

namespace Phi44

/-- The integrals defining `I = ∫_{ℝ⁴} (∫_{[-1/2,1/2]⁴} dy/(4π²|x−y|²))⁴ dx` (line 155) exist, and `I > 0` (proof of
Theorem 11.8, Step 3, line 3791: the inner integral is bounded by `C(1 + |x|)^{-2}`, so its fourth power is integrable on `ℝ⁴`;
the inner integrand has the integrable singularity `|x − y|^{-2}` in four dimensions). -/
def BlockIntegralWellDefined.Stmt : Prop := BlockIntegralIsFinitePositive

end Phi44
