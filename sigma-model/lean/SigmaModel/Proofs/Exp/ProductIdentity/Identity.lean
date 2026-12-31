module

public import SigmaModel.Statements.Exp.ProductAssembly
import SigmaModel.Proofs.Exp.ProductIdentity.Regroup
import SigmaModel.Proofs.Exp.LargeStep.Scales
import SigmaModel.Proofs.Exp.MarkReady.ProductMarkReady
import SigmaModel.Proofs.Exp.Marks.Expansion
import SigmaModel.Proofs.Exp.ProfileSupport.Proof
import SigmaModel.Proofs.Exp.ReferenceWindows.Free
import SigmaModel.Proofs.Exp.ReferenceWindows.Volume
import SigmaModel.Proofs.Exp.InputDensity.Integrable
import SigmaModel.Proofs.Exp.KineticExponent.Proof
import SigmaModel.Proofs.Exp.Exponent.Smooth
import SigmaModel.Proofs.Exp.FreeGaussian.Integral
import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
import SigmaModel.Proofs.Exp.MatrixDomain.Domain
import SigmaModel.Proofs.Exp.Walks.Matrix
import SigmaModel.Proofs.Exp.Cutoffs.Proof
import SigmaModel.Proofs.Exp.MarkReady.PatternDrawReduction
import SigmaModel.Proofs.Exp.PatternTest.Proof
import SigmaModel.Proofs.Exp.PatternComparison.Proof
import SigmaModel.Proofs.Exp.Opened.Product
import SigmaModel.Proofs.Exp.Integrands.Proof
import SigmaModel.Proofs.Exp.PatternIntegrals.Opened
import SigmaModel.Proofs.Exp.Region.Proof

/-!
# ProductIdentity (L1421–L1499, L1501–L1505)

Combine the fixed-pattern identities and finite regrouping at a common regular disk step,
using the regional integral equality. The open input is the large-scale estimate.
-/

public section

namespace SigmaModel

theorem ProductIdentity.proof_of (hScales : LargeScales.Stmt) : ProductIdentity.Stmt := by
  have hLarge := LargeStep.proof_of hScales
  have hMatrix := RestrictedMatrixWalkDomain.proof_of RestrictedWindowDomain.proof hLarge
  have hWalk := MatrixWalkConvergence.proof_of hMatrix RestrictedWindowDomain.proof
  have hBounded := IntegrandBounded.proof_of hWalk
  exact productIdentity ProductMarkReady.proof MarkExpansion.proof FullProfileSupport.proof
    FreeReferenceWindows.proof VolumeBookkeeping.proof InputDensityIntegrable.proof
    (ExponentIdentity.proof_of (KineticExponentIdentity.proof_of hLarge))
    (FreeIntegral.proof_of hMatrix hLarge) CutoffsOne.proof PatternDrawReduction.proof
    FixedPatternTestBound.proof PatternGaussianComparison.proof OpenedProduct.proof hBounded
    OpenedPatternIntegrals.proof PatternRegroup.proof (RegionFree.proof_of hLarge hBounded)

end SigmaModel
