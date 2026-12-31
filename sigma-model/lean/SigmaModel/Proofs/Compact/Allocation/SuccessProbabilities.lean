module

public import SigmaModel.Statements.Compact.Assembly
public import SigmaModel.Proofs.Compact.Allocation.Coefficients
public import SigmaModel.Proofs.Compact.Allocation.Product

/-!
# CompactSuccessProbabilities (P2:L1106–1115, L1130–1154)
-/

public section

namespace SigmaModel

theorem CompactSuccessProbabilities.proof : CompactSuccessProbabilities.Stmt :=
  compactSuccessProbabilitiesAssembly CompactAllocationCoefficients.proof CompactAllocate.proof

end SigmaModel
