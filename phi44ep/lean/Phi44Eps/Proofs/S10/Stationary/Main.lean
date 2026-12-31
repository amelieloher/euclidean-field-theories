module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.Stationary.Equations

/-!
# The stationary equations of the fixed point (Lemma 10.3)

Paper `paper/phi44eps.tex`, lines 3389 and 3542. `fixedPointLimitsStationary_of`: the limits `y_*`, `P_*` and `μ_{n,*}` of the critical law solve the equations of Section 7 with `K` in place of `K_R` and zero in place of
the derivatives `R ∂_R`. The hypotheses are the convergence statements of Proposition 10.1. The formula for the cumulants of the fixed point is not used.
-/

public section

namespace Phi44Eps.Proofs

/-- **Lemma 10.3**, the stationary equations, from Proposition 10.1. -/
theorem fixedPointLimitsStationary_of (h1 : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) (h2 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt)
    (_h3 : Phi44Eps.FixedPointCumulants.Stmt) : Phi44Eps.FixedPointLimits.partStationary.Stmt := by
  obtain ⟨ε₀, h0, h⟩ := FixedStationary.exists_converges h1 h2
  refine ⟨ε₀, h0, fun ε hε hlt => ?_⟩
  have hc := h ε hε hlt
  exact ⟨FixedStationary.mass_stationary hc, fun f hf => FixedStationary.profile_stationary hc hf, fun n hn f hf hinv => FixedStationary.shape_stationary hc hn hf hinv⟩

end Phi44Eps.Proofs
