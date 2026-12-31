module

public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.P1.Walk
import Phi44.Proofs.S1314.Compare
import Phi44.Proofs.S1314.Series

/-!
# `Phi44.Proofs.torusLatticeWalkComparison`

The conditional proof `Phi44.Proofs.torusLatticeWalkComparison_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TorusLatticeWalkComparison.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.torusLatticeWalkComparison : Phi44.TorusLatticeWalkComparison.Stmt :=
  Phi44.Proofs.torusLatticeWalkComparison_of
    Phi44.Proofs.latticeWalkSeriesDomain
    Phi44.Proofs.walkBounds

end
