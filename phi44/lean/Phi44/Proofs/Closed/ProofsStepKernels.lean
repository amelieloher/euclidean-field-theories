module

public import Phi44.Statements.S8a.StepKernels
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.S8a.Kernels

/-!
# `Phi44.Proofs.stepKernels`

The conditional proof `Phi44.Proofs.stepKernels_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.StepKernels.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.stepKernels : Phi44.StepKernels.Stmt :=
  Phi44.Proofs.stepKernels_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.referenceChain
    Phi44.Proofs.referenceChainCompose

end
