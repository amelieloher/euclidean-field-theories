module

public import Phi44Eps.Statements.S10.FixedPoint

/-!
# Lemma 10.3, The fixed point

Paper `paper/phi44eps.tex`, `l.fix.limits`, line 3382: the four parts together. The mathematics is in the proofs of the parts.
-/

public section

namespace Phi44Eps.Proofs

/-- **Lemma 10.3, The fixed point** (line 3382), from its four parts: the invariance, the cumulants, the stationary equations and the dependence on the source. -/
theorem fixedPointLimits_of (h1 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) (h2 : Phi44Eps.FixedPointCumulants.Stmt)
    (h3 : Phi44Eps.FixedPointLimits.partStationary.Stmt) (h4 : Phi44Eps.FixedPointLimits.partLipschitz.Stmt) : Phi44Eps.FixedPointLimits.Stmt :=
  ⟨h1, h2, h3, h4⟩

end Phi44Eps.Proofs
