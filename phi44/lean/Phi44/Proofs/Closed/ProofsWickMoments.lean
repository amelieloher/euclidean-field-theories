module

public import Phi44.Statements.S1011.TunedEnergies
import Phi44.Proofs.Closed.ProofsGaussianChainComparison
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.Cumul.Gaussian
import Phi44.Proofs.S1011.Gauss

/-!
# `Phi44.Proofs.wickMoments`

The conditional proof `Phi44.Proofs.wickMoments_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.WickMoments.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.wickMoments : Phi44.WickMoments.Stmt :=
  Phi44.Proofs.wickMoments_of
    Phi44.Proofs.gaussianChainComparison
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.tunedMass
    Phi44.Proofs.gaussianCumulants

end
