module

public import SigmaModel.Statements.Drift.FiniteAssembly
public import SigmaModel.Proofs.Drift.FoldingJets.Proof
public import SigmaModel.Proofs.Drift.Expansion.Expansion
public import SigmaModel.Proofs.Drift.FiniteJoint.Proof
public import SigmaModel.Proofs.Drift.FiniteConditional.Proof
public import SigmaModel.Proofs.Drift.FiniteCoarse.CoarseLaplace
public import SigmaModel.Proofs.Drift.FiniteDeterminant.Proof
public import SigmaModel.Proofs.Drift.ScalarWick.Proof
public import SigmaModel.Proofs.Drift.JetDefects.Proof
public import SigmaModel.Proofs.Drift.FiniteCoarse.PinnedBounds
public import SigmaModel.Proofs.Drift.FiniteStability.Stability
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-!
# DriftFinite

Paper L2204–2244 and L2472–2484. Assemble the joint and coarse Laplace
expansions, conditional Gaussian coefficients, scalar winding bounds,
jet defects, pinned moment bounds and integrated stability.
-/

public section

namespace SigmaModel

theorem DriftFinite.proof : DriftFinite.Stmt :=
  DriftFinite.of_parts DriftMapFoldingJets.proof DriftExpansion.proof
    DriftFiniteJointLaplace.proof DriftFiniteConditional.proof
    DriftFiniteCoarseLaplace.proof (DriftFiniteDeterminant.proof_of Covariance.proof)
    DriftFiniteScalarWick.proof DriftFiniteJetDefects.proof
    DriftFinitePinnedBounds.proof DriftFiniteStability.proof

end SigmaModel
