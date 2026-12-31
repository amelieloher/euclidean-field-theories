module

public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.Closed.ProofsClosedReferenceZ4Limit
import Phi44.Proofs.Closed.ProofsConsecutiveLevels
import Phi44.Proofs.Closed.ProofsGaussianReferenceOnZ4
import Phi44.Proofs.S7.RefZ4Limit

/-!
# `Phi44.Proofs.consecutiveLevelsOnZ4`

The conditional proof `Phi44.Proofs.consecutiveLevelsOnZ4_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ConsecutiveLevels.onZ4.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.consecutiveLevelsOnZ4 : Phi44.ConsecutiveLevels.onZ4.Stmt :=
  Phi44.Proofs.consecutiveLevelsOnZ4_of
    Phi44.Proofs.Closed.referenceZ4Limit
    Phi44.Proofs.consecutiveLevels
    Phi44.Proofs.gaussianReferenceOnZ4

end
