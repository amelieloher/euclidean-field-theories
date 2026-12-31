module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsLawComparison
import Phi44Eps.Proofs.S10.Unique.Shapes

/-!
# `Phi44Eps.Proofs.fixedPointCumulants`

The conditional proof `Phi44Eps.Proofs.fixedPointCumulants_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointCumulants.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointCumulants : Phi44Eps.FixedPointCumulants.Stmt :=
  Phi44Eps.Proofs.fixedPointCumulants_of
    Phi44Eps.Proofs.criticalLawDecay
    Phi44Eps.Proofs.lawComparison

end
