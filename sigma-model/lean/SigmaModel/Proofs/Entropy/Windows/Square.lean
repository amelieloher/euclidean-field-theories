module

public import SigmaModel.Statements.Entropy.Assembly
public import SigmaModel.Proofs.Entropy.Product.ConditionalProduct
public import SigmaModel.Proofs.Entropy.Product.KernelPinsker

/-!
# EntropyWindowSquare (P2:L5346–5351, L5763).
The assembly combines conditional product entropy, conditional Pinsker,
and the chain rule.
-/

public section

namespace SigmaModel

theorem EntropyWindowSquare.proof : EntropyWindowSquare.Stmt :=
  entropyWindowSquare_of_product EntropyConditionalProduct.proof EntropyKernelPinsker.proof

end SigmaModel
