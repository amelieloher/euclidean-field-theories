module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.S1314.HRes

/-!
# `Phi44.Proofs.hResolventExistsUnique`

The conditional proof `Phi44.Proofs.hResolventExistsUnique_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.HResolventExistsUnique.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.hResolventExistsUnique : Phi44.HResolventExistsUnique.Stmt :=
  Phi44.Proofs.hResolventExistsUnique_of
    Phi44.Proofs.oneFormIdentity

end
