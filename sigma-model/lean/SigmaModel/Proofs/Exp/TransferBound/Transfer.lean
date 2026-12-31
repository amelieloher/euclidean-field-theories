module

public import SigmaModel.Proofs.Exp.TransferBound.Proof

/-!
# DensityTransfer (L1487–L1491, L1507–L1514)

Combine smoothness of the moving marginal integral with its relative-density derivative bound.
-/

public section

namespace SigmaModel

theorem DensityTransfer.proof_of (hS : LargeStep.Stmt)
    (hs : DensityTransferSmooth.Stmt) : DensityTransfer.Stmt :=
  densityTransfer hs (DensityTransferBound.proof_of hS)

end SigmaModel
