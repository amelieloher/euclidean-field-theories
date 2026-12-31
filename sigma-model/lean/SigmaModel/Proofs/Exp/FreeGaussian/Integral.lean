module

public import SigmaModel.Statements.Exp.ProductAssembly
import SigmaModel.Proofs.Exp.FreeChart.Integral
import SigmaModel.Proofs.Exp.FreeGaussian.Gaussian

/-! # FreeIntegral (L1421–L1431, L1457–L1463, L1494–L1499). -/

public section

namespace SigmaModel

theorem FreeIntegral.proof_of (hMatrix : RestrictedMatrixWalkDomain.Stmt)
    (hLarge : LargeStep.Stmt) : FreeIntegral.Stmt :=
  freeIntegral FreeChartIntegral.proof (FreeGaussianIntegral.proof_of hMatrix hLarge)

end SigmaModel
