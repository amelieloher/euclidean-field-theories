module

public import Phi44.Statements.S1314.Mobility
import Phi44.Proofs.Closed.ProofsMobilityPartBound
import Phi44.Proofs.Closed.ProofsMobilityPartExpansion
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.S1314.Assemble

/-!
# `Phi44.Proofs.mobility`

The conditional proof `Phi44.Proofs.mobility_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.Mobility.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.mobility : Phi44.Mobility.Stmt :=
  Phi44.Proofs.mobility_of
    Phi44.Proofs.mobilityPartBound
    Phi44.Proofs.mobilityPartExpansion
    Phi44.Proofs.tunedFlowExists

end
