module

public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.Closed.ProofsKernelTorus
import Phi44.Proofs.Closed.ProofsKernelTunedLimit
import Phi44.Proofs.Closed.ProofsKernelZ4
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.S1314.Assemble

/-!
# `Phi44.Proofs.kernelAndSymbol`

The conditional proof `Phi44.Proofs.kernelAndSymbol_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.KernelAndSymbol.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.kernelAndSymbol : Phi44.KernelAndSymbol.Stmt :=
  Phi44.Proofs.kernelAndSymbol_of
    Phi44.Proofs.kernelZ4
    Phi44.Proofs.kernelTorus
    Phi44.Proofs.kernelTunedLimit
    Phi44.Proofs.tunedFlowExists

end
