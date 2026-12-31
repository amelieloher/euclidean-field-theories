module

public import Phi44.Statements.S7b.ColumnContraction
import Phi44.Proofs.Closed.ProofsCoercivityWithMultiplier
import Phi44.Proofs.Closed.ProofsWeightRenewal
import Phi44.Proofs.S7b.Contract

/-!
# `Phi44.Proofs.columnContraction`

The conditional proof `Phi44.Proofs.columnContraction_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ColumnContraction.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.columnContraction : Phi44.ColumnContraction.Stmt :=
  Phi44.Proofs.columnContraction_of
    Phi44.Proofs.coercivityWithMultiplier
    Phi44.Proofs.weightRenewal

end
