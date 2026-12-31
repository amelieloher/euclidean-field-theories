module

public import Comparator.Static.SolutionBasic
import Phi44.Defs.Lattice
import Phi44.Defs.P1.LatticeOps
import Phi44.Defs.P1.Gibbs
import Phi44.Defs.P1.Critical
import Phi44.Defs.P1.Block
import Phi44.Defs.P1.GaussianCoupling
import Phi44.Defs.P1.Continuum
import Phi44.Statements.P1.CriticalTwoPoint
import Phi44.Statements.P1.SusceptibilityAsymptotics
import Phi44.Statements.P1.BlockCouplingFlow
import Phi44.Statements.P1.GaussianCouplingBound
import Phi44.Statements.P1.WassersteinFreeField
import Phi44.Proofs.Closed.ProofsCriticalTwoPoint
import Phi44.Proofs.Closed.ProofsSusceptibilityAsymptotics
import Phi44.Proofs.Closed.ProofsBlockCouplingFlow
import Phi44.Proofs.Closed.ProofsGaussianCouplingBound
import Phi44.Proofs.Closed.ProofsWassersteinFreeField

/-!
# Proofs for the static results

The definitions of the Gibbs measures, fields, and norms agree by unfolding.
The two structures asserting well-definedness are identified field by field.
-/

namespace Phi44Comparator.Static

private theorem criticalObjectsWellDefined_iff (g : ℝ) :
    CriticalObjectsWellDefined g ↔ Phi44.CriticalObjectsWellDefined g := by
  constructor <;> rintro ⟨hSpec, hFree, hChi, hPos, hLimit, hGreen⟩ <;>
    exact ⟨hSpec, hFree, hChi, hPos, hLimit, hGreen⟩

private theorem criticalLawWellDefined_iff (g : ℝ) :
    CriticalLawWellDefined g ↔ Phi44.CriticalLawWellDefined g := by
  constructor <;> rintro ⟨hSpec, hWeak, hFree, hNonneg, hChi⟩ <;>
    exact ⟨hSpec, hWeak, hFree, hNonneg, hChi⟩

private theorem criticalTwoPoint_iff : TheoremA ↔ Phi44.CriticalTwoPoint.Stmt := by
  unfold TheoremA Phi44.CriticalTwoPoint.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

private theorem susceptibilityAsymptotics_iff : Proposition11 ↔ Phi44.SusceptibilityAsymptotics.Stmt := by
  unfold Proposition11 Phi44.SusceptibilityAsymptotics.Stmt
  simp only [criticalLawWellDefined_iff]
  exact Iff.rfl

private theorem blockCouplingFlow_iff : TheoremB ↔ Phi44.BlockCouplingFlow.Stmt := by
  unfold TheoremB Phi44.BlockCouplingFlow.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

private theorem gaussianCouplingBound_iff : TheoremC ↔ Phi44.GaussianCouplingBound.Stmt := by
  unfold TheoremC Phi44.GaussianCouplingBound.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

private theorem wassersteinFreeField_iff : Corollary12 ↔ Phi44.WassersteinFreeField.Stmt := by
  unfold Corollary12 Phi44.WassersteinFreeField.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

/-- Theorem A, Proposition 1.1, Theorems B and C, and Corollary 1.2 of Armstrong and Loher. -/
public theorem main : TheoremA ∧ Proposition11 ∧ TheoremB ∧ TheoremC ∧ Corollary12 :=
  ⟨criticalTwoPoint_iff.mpr Phi44.Proofs.criticalTwoPoint,
    susceptibilityAsymptotics_iff.mpr Phi44.Proofs.susceptibilityAsymptotics,
    blockCouplingFlow_iff.mpr Phi44.Proofs.blockCouplingFlow,
    gaussianCouplingBound_iff.mpr Phi44.Proofs.gaussianCouplingBound,
    wassersteinFreeField_iff.mpr Phi44.Proofs.wassersteinFreeField⟩

end Phi44Comparator.Static
