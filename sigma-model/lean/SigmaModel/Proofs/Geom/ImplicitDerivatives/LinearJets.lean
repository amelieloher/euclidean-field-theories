module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Higher derivatives of the linear part of the force equation, P2:L1053. -/

public section

namespace SigmaModel.ImplicitDerivatives

/-- Higher derivatives of a continuous linear map vanish. -/
theorem linear_higher_deriv {𝕜 E G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (L : E →L[𝕜] G) (p : E) (k : ℕ) (hk : 1 < k) : iteratedFDeriv 𝕜 k L p = 0 := by
  cases k with
  | zero => omega
  | succ n =>
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    simp [ContinuousLinearMap.fderiv, iteratedFDeriv_const_of_ne (show n ≠ 0 by omega)]

end SigmaModel.ImplicitDerivatives
