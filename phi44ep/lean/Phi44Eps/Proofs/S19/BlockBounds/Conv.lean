module

public import Phi44Eps.Statements.S19.KernelStatements
import Phi44Eps.Proofs.S19.BlockBounds.Weights

/-!
# Convolutions in the norms with weights

Paper `paper/phi44eps.tex`, line 8231 (e.upper.conv).
-/

public section

namespace Phi44Eps.Proofs

/-- **Convolutions in the norms with weights** (`Phi44Eps.BlockBounds.partConv.Stmt`). -/
theorem blockBoundsConv : Phi44Eps.BlockBounds.partConv.Stmt := fun B hR h a f _ hm =>
  BlockWeights.sum_conv_sq_le (ε := B.ε) hR h a f hm

end Phi44Eps.Proofs
