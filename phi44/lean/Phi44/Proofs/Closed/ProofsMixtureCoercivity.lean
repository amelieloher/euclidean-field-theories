module

public import Phi44.Statements.S7b.MixtureCoercivity
import Phi44.Proofs.Closed.ProofsCoercivityWithMultiplier
import Phi44.Proofs.S7b.Mix

/-!
# `Phi44.Proofs.mixtureCoercivity`

The conditional proof `Phi44.Proofs.mixtureCoercivity_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.MixtureCoercivity.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.mixtureCoercivity : Phi44.MixtureCoercivity.Stmt :=
  Phi44.Proofs.mixtureCoercivity_of
    Phi44.Proofs.coercivityWithMultiplier

end
