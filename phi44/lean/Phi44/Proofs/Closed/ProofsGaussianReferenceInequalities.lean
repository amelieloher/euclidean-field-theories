module

public import Phi44.Statements.S7.ReferenceInequalities
import Phi44.Proofs.Foundations.Fnd.Ineq.Blocks
import Phi44.Proofs.Foundations.Fnd.Ineq.Boxes
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Phi44.Proofs.Foundations.Fnd.SobHardy.Continuum
import Phi44.Proofs.Foundations.Fnd.SobHardy.Lattice
import Phi44.Proofs.Foundations.Fnd.SobHardy.Torus
import Phi44.Proofs.S7.RefIneq

/-!
# `Phi44.Proofs.gaussianReferenceInequalities`

The conditional proof `Phi44.Proofs.gaussianReferenceInequalities_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianReference.inequalities.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianReferenceInequalities : Phi44.GaussianReference.inequalities.Stmt :=
  Phi44.Proofs.gaussianReferenceInequalities_of
    Phi44.Proofs.neumannPoincareBox
    Phi44.Proofs.blockPoincare
    Phi44.Proofs.conjugationIdentity
    Phi44.Proofs.hardyR4
    Phi44.Proofs.latticeSobolevHardy
    Phi44.Proofs.torusSobolevHardy

end
