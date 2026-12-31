module

public import Phi44.Statements.S7b.WeightedCumulants
import Phi44.Proofs.Closed.ProofsCumulantBoundsSplit
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Split
import Phi44.Proofs.S7b.Cumul

/-!
# `Phi44.Proofs.weightedCumulantBounds`

The conditional proof `Phi44.Proofs.weightedCumulantBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.WeightedCumulantBounds.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.weightedCumulantBounds : Phi44.WeightedCumulantBounds.Stmt :=
  Phi44.Proofs.weightedCumulantBounds_of
    Phi44.Proofs.cumulantBoundsSplit
    Phi44.Proofs.jointCumulantMultilinear
    Phi44.Proofs.partitionCumulantEqZeroOfSplit

end
