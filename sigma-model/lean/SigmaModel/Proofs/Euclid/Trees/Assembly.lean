module

public import SigmaModel.Statements.Euclid.Assembly
public import SigmaModel.Proofs.Euclid.Trees.RecursionToTree
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
public import SigmaModel.Proofs.Euclid.ParamFlow.Exists
public import SigmaModel.Proofs.Euclid.Noise.Exists
public import SigmaModel.Proofs.Euclid.ParamFlow.Duhamel
public import SigmaModel.Proofs.Euclid.Heat.Invariant
public import SigmaModel.Proofs.Euclid.ParamMoments.UniformMoments
public import SigmaModel.Proofs.Euclid.ParamMoments.MeanLimit
public import SigmaModel.Proofs.Euclid.Recursion.RootEstimate

/-!
# Finite-time and equilibrium tree estimates
P2:L2625–2641. Assemble the root estimate, finite expansion and mean limit.
-/

public section

namespace SigmaModel

theorem EuclidFiniteTree.proof : EuclidFiniteTree.Stmt :=
  euclidFiniteTree_assembly
    (EuclidRootEstimate.proof_of EuclidFlowInvariant.proof EuclidParamDuhamel.proof
      (EuclidParamUniformMoments.proof_of EuclidFlowInvariant.proof EuclidParamDuhamel.proof))
    EuclidRecursionToTree.proof

theorem EuclidLogTree.proof : EuclidLogTree.Stmt :=
  euclidLogTree_assembly EuclidNoiseExists.proof EuclidParamFlowExists.proof
    (EuclidParamMeanLimit.proof_of EuclidFlowInvariant.proof EuclidParamDuhamel.proof)
    EuclidFiniteTree.proof EuclidLogDerivative.proof

end SigmaModel
