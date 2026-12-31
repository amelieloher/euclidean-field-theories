module

public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.Closed.ProofsLinearEquationLoss
import Phi44Eps.Proofs.S1314.Sources.Start

/-!
# `Phi44Eps.Proofs.massJetAtStart`

The conditional proof `Phi44Eps.Proofs.massJetAtStart_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.MassJetAtStart.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.massJetAtStart : Phi44Eps.MassJetAtStart.Stmt :=
  Phi44Eps.Proofs.massJetAtStart_of
    Phi44Eps.Proofs.linearEquationLoss

end
