module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.S9.LinearEquation.Main
import Phi44Eps.Proofs.S9.Transfer.JetIntegral
import Phi44Eps.Proofs.S9.Transfer.TwoLaw
import Phi44Eps.Proofs.S10.Compare.Main
import Phi44Eps.Proofs.S10.Decay.Main
import Phi44Eps.Proofs.S10.Unique.Functional
import Phi44Eps.Proofs.S20.SquareSize.Main

/-!
# The size of `σ_t`

Paper `paper/phi44eps.tex`, e.lower.usize (line 8860). The proof of Proposition 20.4 uses this bound, and with it the size and the sign of `g_*` (Section 10). It follows from the theorems that are proved for the linear equation, for the
comparison of two laws and for the uniqueness of the fixed point.
-/

public section

namespace Phi44Eps.Proofs.LowerStep

/-- (e.lower.usize), without hypotheses. -/
theorem squareSize : Phi44Eps.LowerSquareSize.Stmt :=
  have h := lawComparison_of (linearEquationTwoLaws_of sourceTransferTwoLaws jetSeriesIntegral)
  lowerSquareSize_of (fixedPointUniquenessFunctional_of (criticalLawDecay_of h) h)

end Phi44Eps.Proofs.LowerStep
