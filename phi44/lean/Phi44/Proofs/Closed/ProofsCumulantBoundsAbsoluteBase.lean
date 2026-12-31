module

public import Phi44.Statements.S7b.CumulantBounds
import Phi44.Proofs.Closed.ProofsCumulantBoundsSplit
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Split
import Phi44.Proofs.S7b.Cumul

/-!
# `Phi44.Proofs.cumulantBoundsAbsoluteBase`

The conditional proof `Phi44.Proofs.cumulantBoundsAbsoluteBase_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CumulantBounds.AbsoluteBase.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.cumulantBoundsAbsoluteBase : Phi44.CumulantBounds.AbsoluteBase.Stmt :=
  Phi44.Proofs.cumulantBoundsAbsoluteBase_of
    Phi44.Proofs.cumulantBoundsSplit
    Phi44.Proofs.jointCumulantMultilinear
    Phi44.Proofs.partitionCumulantEqZeroOfSplit

end
