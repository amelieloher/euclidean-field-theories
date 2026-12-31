module

public import Phi44.Statements.S9.TwoMassesAtStop
import Phi44.Proofs.Closed.ProofsBelowTunedMass
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsGhsInequality
import Phi44.Proofs.Closed.ProofsInfraredBound
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsSumOfLevelField
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.TwoMasses

/-!
# `Phi44.Proofs.twoMassesAtStop`

The conditional proof `Phi44.Proofs.twoMassesAtStop_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TwoMassesAtStop.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.twoMassesAtStop : Phi44.TwoMassesAtStop.Stmt :=
  Phi44.Proofs.twoMassesAtStop_of
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.belowTunedMass
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.referenceChain
    Phi44.Proofs.sumOfLevelField
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.ghsInequality
    Phi44.Proofs.infraredBound
    Phi44.Proofs.dataGibbsIsProbability
    Phi44.Proofs.flowDomain
    Phi44.Proofs.torusFourier

end
