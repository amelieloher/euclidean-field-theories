module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.LimitPoints.Continuity

/-!
# Limit points: continuity in the times

`KPZ.SHF.limitContinuity : LimitContinuity.Stmt` — a reference limit point is continuous in
probability in the times: the time modulus of the mollified flows
(`KPZ.SHF.timeModulus`) passes to the limit through the convergence in law of pairs
of pairings and the bounded continuous function `min(1, |x - y|)`
(`LimitPoints/Continuity.lean`).
-/

namespace KPZ.SHF

/-- **Continuity in probability in the times of the limit points**. -/
public theorem limitContinuity : LimitContinuity.Stmt := by
  intro η Ω _ P _ Z hZ s t hst f
  exact LimitPointsProof.limitContinuity_of hZ hst f

end KPZ.SHF
