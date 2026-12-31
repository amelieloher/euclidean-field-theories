module

public import Phi44.Statements.Foundations.P1b.Dynamics
import Phi44.Proofs.P1.Kernel4
import Phi44.Proofs.P1.Linear.Existence

/-!
# `Phi44.Proofs.linearDynamicsExists`

The conditional proof `Phi44.Proofs.linearDynamicsExists_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.LinearDynamicsExists.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.linearDynamicsExists : Phi44.LinearDynamicsExists.Stmt :=
  Phi44.Proofs.linearDynamicsExists_of
    Phi44.Proofs.freeFieldCovarianceIntegrable

end
