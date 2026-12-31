module

public import Phi44.Statements.S8a.Interp
import Phi44.Proofs.Closed.ProofsCumulantBoundsLargeBase
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsInterpolatedStep
import Phi44.Proofs.Closed.ProofsJointCumulantDerivCoarse
import Phi44.Proofs.S8a.Cumbd

/-!
# `Phi44.Proofs.perturbationCumulants`

The conditional proof `Phi44.Proofs.perturbationCumulants_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.PerturbationCumulants.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.perturbationCumulants : Phi44.PerturbationCumulants.Stmt :=
  Phi44.Proofs.perturbationCumulants_of
    Phi44.Proofs.cumulantBoundsLargeBase
    Phi44.Proofs.jointCumulantDerivCoarse
    Phi44.Proofs.interpolatedStep
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.gaussianReference

end
