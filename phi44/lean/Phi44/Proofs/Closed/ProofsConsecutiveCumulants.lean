module

public import Phi44.Statements.S1011.TwoTori
import Phi44.Proofs.Closed.ProofsConsecutiveLevels
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsGaussianChainComparison
import Phi44.Proofs.Closed.ProofsGaussianChainIsChain
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsJointCumulantDerivParameter
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsQuarticDifference
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsTunedEnergiesPartHdiff
import Phi44.Proofs.Closed.ProofsTunedEnergiesPartProfile
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTwoChains
import Phi44.Proofs.Closed.ProofsTwoToriSameLevels
import Phi44.Proofs.Closed.ProofsWickMoments
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.S1011.Cum

/-!
# `Phi44.Proofs.consecutiveCumulants`

The conditional proof `Phi44.Proofs.consecutiveCumulants_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ConsecutiveCumulants.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.consecutiveCumulants : Phi44.ConsecutiveCumulants.Stmt :=
  Phi44.Proofs.consecutiveCumulants_of
    Phi44.Proofs.twoToriSameLevels
    Phi44.Proofs.quarticDifference
    Phi44.Proofs.tunedEnergiesPartProfile
    Phi44.Proofs.tunedEnergiesPartHdiff
    Phi44.Proofs.twoChains
    Phi44.Proofs.gaussianChainComparison
    Phi44.Proofs.wickMoments
    Phi44.Proofs.gaussianChainIsChain
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.consecutiveLevels
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.referenceChain
    Phi44.Proofs.referenceChainCompose
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowExports
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.jointCumulantDerivParameter
    Phi44.Proofs.observationPosterior
    Phi44.Proofs.gibbsLawQuadratic
    Phi44.Proofs.flowDomain

end
