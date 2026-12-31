module

public import SigmaModel.Statements.Euclid.Assembly
public import SigmaModel.Proofs.Euclid.Inverse.Exists
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral

/-! # Conditional velocity identity (P2:L3083, L3141–3145). -/

public section

namespace SigmaModel

theorem EuclidVelocityIdentity.proof_of
    (hc : EuclidCovarianceIdentity.Stmt) :
    EuclidVelocityIdentity.Stmt :=
  euclidVelocity_assembly EuclidNormalize.proof Bg.HasPolynomialJetsAlgebra.proof
    EuclidFamilyJets.proof EuclidInverseExists.proof hc EuclidExpectationDerivative.proof

end SigmaModel
