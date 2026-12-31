module

public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.Closed.ProofsLinearEquationLoss
import Phi44Eps.Proofs.S1314.Sources.Energy

/-!
# `Phi44Eps.Proofs.responseAtSources`

The conditional proof `Phi44Eps.Proofs.responseAtSources_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ResponseAtSources.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.responseAtSources : Phi44Eps.ResponseAtSources.Stmt :=
  Phi44Eps.Proofs.responseAtSources_of
    Phi44Eps.Proofs.linearEquationLoss

end
