module

public import Phi44.Statements.S7.Coercivity
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceInequalities
import Phi44.Proofs.Foundations.Fnd.Ineq.Blocks
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Phi44.Proofs.Foundations.Fnd.SobHardy.Torus
import Phi44.Proofs.S7.Coercive
import Phi44.Proofs.S7.Deltaw

/-!
# `Phi44.Proofs.coercivityWithMultiplier`

The conditional proof `Phi44.Proofs.coercivityWithMultiplier_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CoercivityWithMultiplier.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.coercivityWithMultiplier : Phi44.CoercivityWithMultiplier.Stmt :=
  Phi44.Proofs.coercivityWithMultiplier_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceInequalities
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.boundsAtEveryFieldDeltaw
    Phi44.Proofs.blockPoincare
    Phi44.Proofs.schurTest
    Phi44.Proofs.conjugationIdentity
    Phi44.Proofs.torusSobolevHardy

end
