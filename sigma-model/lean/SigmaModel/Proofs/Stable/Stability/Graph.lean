module

public import SigmaModel.Statements.Stable.Limit
import SigmaModel.Statements.Stable.Assembly
import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz
import SigmaModel.Proofs.Stable.Initial.Roots
import SigmaModel.Proofs.Stable.Initial.Heat
import SigmaModel.Proofs.Stable.Lines.AxisStable
import SigmaModel.Proofs.Stable.Lines.StableAxis
import SigmaModel.Proofs.Stable.Lines.DeformationLeading
import SigmaModel.Proofs.Stable.Flow.RotorDeformationContinuous
import SigmaModel.Proofs.Stable.Flow.RotorDeformationEven
import SigmaModel.Proofs.Stable.Collision.Collision
import SigmaModel.Proofs.Stable.Collision.UndoDeformation
import SigmaModel.Proofs.Stable.Translate.Limit
import SigmaModel.Proofs.Stable.Equation.Product
import SigmaModel.Proofs.Stable.Equation.Conjugation
import SigmaModel.Proofs.Stable.Quadratic.Collision
import SigmaModel.Proofs.Stable.Cone.Wave
import SigmaModel.Proofs.Stable.Cone.Collision
import SigmaModel.Proofs.Stable.Free.Convergence
import SigmaModel.Proofs.Stable.Transform.GraphTransform

/-!
# Stable polynomials and the rotor graph transform

Proofs of `RotorPolynomialStability`, `RotorTransformLimit` and `RotorGraph`
(t.mass.graph, L6400–L6407 and L6409–L6498), using the assemblies in
`SigmaModel.Statements.Stable.Assembly`.
-/

public section

namespace SigmaModel

/-- L6409–L6492. The heat regulator starts the deformation, and the cone inequality
rules out collisions. Hurwitz removes the regulator at the endpoint. -/
theorem RotorPolynomialStability.proof : RotorPolynomialStability.Stmt :=
  assembleRotorPolynomialStability Bg.HurwitzTube.proof RotorInitialRoots.proof
    RotorAxisHeat.proof RotorAxisStable.proof RotorDeformationLeading.proof
    RotorDeformationContinuous.proof RotorCollision.proof RotorUndoDeformation.proof
    RotorTranslateLimit.proof RotorLimitProductEquation.proof RotorPDE.proof
    RotorCollisionQuadratic.proof RotorWaveNonnegative.proof RotorCollisionLowerBound.proof
    RotorDeformationEven.proof

/-- L6493–L6498. The locally uniform limit inherits stability by Hurwitz, using
the positive value at zero for both nontriviality and normalization. -/
theorem RotorTransformLimit.proof : RotorTransformLimit.Stmt :=
  assembleRotorTransformLimit Bg.HurwitzTube.proof RotorPolynomialStability.proof
    RotorTransformConvergence.proof RotorTransformAnalytic.proof

/-- L6400–L6407. The stable approximants and limit, the line criterion,
and the probability-law normalization give the graph theorem. -/
theorem RotorGraph.proof : RotorGraph.Stmt :=
  assembleRotorGraph RotorPolynomialStability.proof RotorTransformLimit.proof
    RotorStableAxis.proof RotorAxisStable.proof RotorTransformNormalization.proof

end SigmaModel
