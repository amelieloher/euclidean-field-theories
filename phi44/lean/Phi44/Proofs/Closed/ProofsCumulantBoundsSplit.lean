module

public import Phi44.Statements.S7b.CumulantBounds
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Foundations.Fnd.Cumul.Split
import Phi44.Proofs.S7b.Split

/-!
# `Phi44.Proofs.cumulantBoundsSplit`

The conditional proof `Phi44.Proofs.cumulantBoundsSplit_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CumulantBounds.Split.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.cumulantBoundsSplit : Phi44.CumulantBounds.Split.Stmt :=
  Phi44.Proofs.cumulantBoundsSplit_of
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.partitionCumulantEqZeroOfSplit

end
