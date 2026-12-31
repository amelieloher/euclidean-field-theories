module

public import SigmaModel.Statements.Exp.ProductAssembly
import SigmaModel.Proofs.Exp.PatternTest.Proof
import SigmaModel.Proofs.Exp.PatternComparison.Proof

/-! # PatternGaussianIntegral (L1421–L1431, L1494–L1499)

Apply the checked assembly of the fixed-pattern test and Gaussian comparison.
-/

public section

namespace SigmaModel

theorem PatternGaussianIntegral.proof : PatternGaussianIntegral.Stmt :=
  patternGaussianIntegral FixedPatternTestBound.proof PatternGaussianComparison.proof

end SigmaModel
