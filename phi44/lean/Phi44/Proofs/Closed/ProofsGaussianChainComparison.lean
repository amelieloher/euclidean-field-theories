module

public import Phi44.Statements.S1011.TunedEnergies
import Phi44.Proofs.Closed.ProofsFlowCoefficients
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsGaussianChainIsChain
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsOneStepPartA
import Phi44.Proofs.Closed.ProofsTunedEnergiesPartHdiff
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTwoChains
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Phi44.Proofs.S1011.Gauss

/-!
# `Phi44.Proofs.gaussianChainComparison`

The conditional proof `Phi44.Proofs.gaussianChainComparison_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianChainComparison.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianChainComparison : Phi44.GaussianChainComparison.Stmt :=
  Phi44.Proofs.gaussianChainComparison_of
    Phi44.Proofs.twoChains
    Phi44.Proofs.tunedEnergiesPartHdiff
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowExports
    Phi44.Proofs.oneStepPartA
    Phi44.Proofs.flowCoefficients
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianChainIsChain
    Phi44.Proofs.gibbsLawQuadratic
    Phi44.Proofs.flowDomain

end
