module

public import SigmaModel.Statements.Euclid.Assembly
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Inverse.Exists
public import SigmaModel.Proofs.Euclid.Inverse.Energy

/-!
# Weighted covariance and Poincaré
P2:L2786–2788, L3597–3601. Apply the covariance assemblies
to the weak inverse and the corresponding energy bounds.
-/

public section

namespace SigmaModel

theorem EuclidWeightedCovariance.proof_of
    (hi : EuclidWeightedInverse.Stmt) (hc : EuclidCovarianceIdentity.Stmt) :
    EuclidWeightedCovariance.Stmt :=
  euclidWeightedCovariance_assembly EuclidNormalize.proof Bg.HasPolynomialJetsAlgebra.proof
    EuclidInverseExists.proof hi hc

theorem EuclidPoincare.proof_of
    (hc : EuclidCovarianceIdentity.Stmt) : EuclidPoincare.Stmt :=
  euclidPoincare_assembly EuclidNormalize.proof Bg.HasPolynomialJetsAlgebra.proof
    EuclidInverseExists.proof EuclidInverseEnergy.proof hc

end SigmaModel
