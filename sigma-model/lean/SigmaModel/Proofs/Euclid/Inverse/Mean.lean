module

public import SigmaModel.Statements.Euclid.Assembly
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-! # Constant tests for EuclidInverseMean (P2:L3169–3177). -/

public section

namespace SigmaModel

theorem EuclidInverseMean.proof : EuclidInverseMean.Stmt :=
  euclidInverseMean_assembly Bg.HasPolynomialJetsAlgebra.proof

end SigmaModel
