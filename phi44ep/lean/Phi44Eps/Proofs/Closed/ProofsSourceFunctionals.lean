module

public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.Closed.ProofsLinearEquationLoss
import Phi44Eps.Proofs.S1314.Sources.Functionals

/-!
# `Phi44Eps.Proofs.sourceFunctionals`

The conditional proof `Phi44Eps.Proofs.sourceFunctionals_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.SourceFunctionals.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.sourceFunctionals : Phi44Eps.SourceFunctionals.Stmt :=
  Phi44Eps.Proofs.sourceFunctionals_of
    Phi44Eps.Proofs.linearEquationLoss

end
