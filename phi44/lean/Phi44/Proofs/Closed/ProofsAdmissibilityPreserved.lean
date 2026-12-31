module

public import Phi44.Statements.S7b.AdmissibilityPreserved
import Phi44.Proofs.Closed.ProofsAdmissibilityPreservedOrderFive
import Phi44.Proofs.Closed.ProofsAdmissibilityPreservedOrdersTwoToFour
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsStepImageRegular
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Minimizer
import Phi44.Proofs.S7b.Adm

/-!
# `Phi44.Proofs.admissibilityPreserved`

The conditional proof `Phi44.Proofs.admissibilityPreserved_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.AdmissibilityPreserved.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.admissibilityPreserved : Phi44.AdmissibilityPreserved.Stmt :=
  Phi44.Proofs.admissibilityPreserved_of
    Phi44.Proofs.admissibilityPreservedOrdersTwoToFour
    Phi44.Proofs.admissibilityPreservedOrderFive
    Phi44.Proofs.stepImageRegular
    Phi44.Proofs.uniformlyConvexMinimizer
    Phi44.Proofs.boundsAtEveryField

end
