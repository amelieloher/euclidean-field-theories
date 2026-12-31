module

public import SigmaModel.Statements.Geom.HalfInteger
public import SigmaModel.Proofs.Geom.HalfInteger.Gaussian
public import SigmaModel.Proofs.Geom.HalfInteger.PowerIntegral

/-! HalfIntegerPowerSum, P2:L3968–3970. -/

public section

namespace SigmaModel

theorem HalfIntegerPowerSum.proof : HalfIntegerPowerSum.Stmt := by
  intro v p hv hp
  exact HalfInteger.quadratic_power_sum_le (fun l : ℤ => (l : ℝ) + 1 / 2)
    HalfInteger.gaussian_half_sum_le v p hv hp

end SigmaModel
