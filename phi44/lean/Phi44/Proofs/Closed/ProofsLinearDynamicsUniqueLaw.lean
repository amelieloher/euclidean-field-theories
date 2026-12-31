module

public import Phi44.Statements.Foundations.P1b.Dynamics
import Phi44.Proofs.P1.Kernel4
import Phi44.Proofs.P1.Linear

/-!
# `Phi44.Proofs.linearDynamicsUniqueLaw`

The conditional proof `Phi44.Proofs.linearDynamicsUniqueLaw_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.LinearDynamicsUniqueLaw.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.linearDynamicsUniqueLaw : Phi44.LinearDynamicsUniqueLaw.Stmt :=
  Phi44.Proofs.linearDynamicsUniqueLaw_of
    Phi44.Proofs.freeFieldCovarianceIntegrable

end
