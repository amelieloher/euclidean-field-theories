module

public import Phi44.Statements.S8b.OddObservables
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsBrascampLieb
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsLevelMoments
import Phi44.Proofs.Closed.ProofsOddObservableStep
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.S8b.Odd

/-!
# `Phi44.Proofs.oddObservable`

The conditional proof `Phi44.Proofs.oddObservable_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.OddObservable.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.oddObservable : Phi44.OddObservable.Stmt :=
  Phi44.Proofs.oddObservable_of
    Phi44.Proofs.oddObservableStep
    Phi44.Proofs.levelMoments
    Phi44.Proofs.brascampLieb
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.tunedMass
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.observationPosterior
    Phi44.Proofs.flowDomain

end
