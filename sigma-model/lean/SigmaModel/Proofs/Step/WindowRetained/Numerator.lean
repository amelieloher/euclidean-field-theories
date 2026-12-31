module

public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! Numerators with the strength denominator removed, LowWindowRetainedBound,
L1914–L1922 and L2038. -/

public section

namespace SigmaModel.WindowRetained

theorem eps_sq_mul_strength (X : StepData) (hb : 0 < X.b) :
    X.eps ^ 2 * X.b = 1 := by
  unfold StepData.eps
  rw [inv_pow, Real.sq_sqrt hb.le, inv_mul_cancel₀ hb.ne']

end SigmaModel.WindowRetained
