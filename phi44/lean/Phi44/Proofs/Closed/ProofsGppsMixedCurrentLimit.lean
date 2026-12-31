module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
import Phi44.Proofs.Closed.ProofsExtremalMeasures
import Phi44.Proofs.Closed.ProofsFkgContinuous
import Phi44.Proofs.Closed.ProofsFreeStateExistsLegacy
import Phi44.Proofs.Closed.ProofsFreeStateIsTemperedGibbs
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGppsCurrentExpansion
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.Foundations.GPPS.Limit

/-!
# `Phi44.Proofs.gppsMixedCurrentLimit`

The conditional proof `Phi44.Proofs.gppsMixedCurrentLimit_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSMixedCurrentLimit.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsMixedCurrentLimit : Phi44.GPPSMixedCurrentLimit.Stmt :=
  Phi44.Proofs.gppsMixedCurrentLimit_of
    Phi44.Proofs.gppsCurrentExpansion
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.extremalMeasures
    Phi44.Proofs.fkgContinuous
    Phi44.Proofs.griffithsGinibre
    Phi44.Proofs.freeStateExistsLegacy
    Phi44.Proofs.freeStateIsTemperedGibbs

end
