module

public import Phi44.Statements.S7b.CumulantBounds
import Phi44.Proofs.Closed.ProofsCumulantBoundsSplit
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Split
import Phi44.Proofs.S7b.Cumul

/-!
# `Phi44.Proofs.cumulantBoundsLargeBase`

The conditional proof `Phi44.Proofs.cumulantBoundsLargeBase_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CumulantBounds.LargeBase.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.cumulantBoundsLargeBase : Phi44.CumulantBounds.LargeBase.Stmt :=
  Phi44.Proofs.cumulantBoundsLargeBase_of
    Phi44.Proofs.cumulantBoundsSplit
    Phi44.Proofs.jointCumulantMultilinear
    Phi44.Proofs.partitionCumulantEqZeroOfSplit

end
