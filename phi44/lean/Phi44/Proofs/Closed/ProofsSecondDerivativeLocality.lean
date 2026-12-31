module

public import Phi44.Statements.S12.SecondDerivativeLocality
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.S12.Locality

/-!
# `Phi44.Proofs.secondDerivativeLocality`

The conditional proof `Phi44.Proofs.secondDerivativeLocality_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.SecondDerivativeLocality.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.secondDerivativeLocality : Phi44.SecondDerivativeLocality.Stmt :=
  Phi44.Proofs.secondDerivativeLocality_of
    Phi44.Proofs.oneFormIdentity
    Phi44.Proofs.flowDomain

end
