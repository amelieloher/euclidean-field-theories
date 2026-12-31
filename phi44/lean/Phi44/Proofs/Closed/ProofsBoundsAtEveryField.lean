module

public import Phi44.Statements.S7.BoundsAtEveryField
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceInequalities
import Phi44.Proofs.Foundations.Fnd.Ineq.Blocks
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Phi44.Proofs.S7.Convex
import Phi44.Proofs.S7.Deltaw

/-!
# `Phi44.Proofs.boundsAtEveryField`

The conditional proof `Phi44.Proofs.boundsAtEveryField_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.BoundsAtEveryField.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.boundsAtEveryField : Phi44.BoundsAtEveryField.Stmt :=
  Phi44.Proofs.boundsAtEveryField_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceInequalities
    Phi44.Proofs.boundsAtEveryFieldDeltaw
    Phi44.Proofs.blockPoincare
    Phi44.Proofs.schurTest

end
