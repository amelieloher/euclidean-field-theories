module

public import SigmaModel.Statements.Stable.Comparison
import SigmaModel.Statements.Stable.Assembly
import SigmaModel.Proofs.Stable.Stability.Graph
import SigmaModel.Proofs.Stable.Transform.GraphTransform
import SigmaModel.Proofs.Stable.Restriction.Fields
import SigmaModel.Proofs.Stable.Logarithm.OneSide
import SigmaModel.Proofs.Stable.Logarithm.PolynomialBounds
import SigmaModel.Proofs.Stable.Logarithm.MixedDerivatives
import SigmaModel.Proofs.Stable.Cumulants.Directional
import SigmaModel.Proofs.Stable.Cumulants.Coordinate
import SigmaModel.Proofs.Stable.Covariance.Monomial
import SigmaModel.Proofs.Stable.Covariance.Polynomial
import SigmaModel.Proofs.Stable.Positivity.Correlation
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Derivative
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.LinearCombination
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.LeonovShiryaev
import SigmaModel.Proofs.Bg.Complex.Basic.NormEquiv

/-!
# PolynomialComparison (L6502–L6509, L6511–L6555)

The graph stability theorem yields mixed logarithmic derivative estimates,
then mixed cumulant estimates and finally the polynomial covariance bound.
-/

public section

namespace SigmaModel

theorem PolynomialComparison.proof : PolynomialComparison.Stmt :=
  assemblePolynomialComparison RotorPolynomialStability.proof RotorTransformLimit.proof
    RotorTransformNormalization.proof RotorRestrictFields.proof RotorLogOneSide.proof
    RotorLogPolynomialBounds.proof RotorMixedDerivatives.proof RotorDirectionalCumulants.proof
    RotorCoordinateCumulants.proof RotorMonomialCovariance.proof RotorPolynomialReduction.proof
    RotorCorrelationNonnegative.proof Bg.SphereUniform.proof Bg.JointCumulantDerivative.proof
    Bg.JointCumulantLinearCombination.proof Bg.NormEquiv.proof Bg.LeonovShiryaev.proof

end SigmaModel
