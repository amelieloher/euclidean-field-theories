module

public import Phi44.Statements.S7b.TransferBounds
import Phi44.Proofs.Closed.ProofsHsInverseWeightedBound
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Foundations.Fnd.SobHardy.Torus
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Inv

/-!
# `Phi44.Proofs.transferBounds`

The conditional proof `Phi44.Proofs.transferBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransferBounds.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transferBounds : Phi44.TransferBounds.Stmt :=
  Phi44.Proofs.transferBounds_of
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.torusSobolevHardy
    Phi44.Proofs.hsInverseWeightedBound
    Phi44.Proofs.gibbsLawExpMoments

end
