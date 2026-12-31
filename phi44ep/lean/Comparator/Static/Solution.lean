module

public import Comparator.Static.SolutionBasic
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.Main.TheoremB.Main
import Phi44Eps.Proofs.Main.TheoremC.Main
import Phi44Eps.Proofs.Main.TheoremD.Main
import Phi44Eps.Proofs.Main.TheoremE.Main

/-!
# Proof of the Static challenge

The copied definitions unfold to those of the library. The only structure among them, `CriticalObjectsWellDefined`, is matched field by field; then each copied statement is the
library's statement, and the library proves it.
-/

namespace Phi44EpsComparator.Static

open scoped ENNReal

private theorem criticalObjectsWellDefined_iff (ε : ℝ) (g : ℝ≥0∞) : CriticalObjectsWellDefined ε g ↔ Phi44Eps.CriticalObjectsWellDefined ε g := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem theoremA_iff : TheoremA ↔ Phi44Eps.CriticalPoint.Stmt := by
  unfold TheoremA Phi44Eps.CriticalPoint.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

private theorem theoremB_iff : TheoremB ↔ Phi44Eps.CriticalTwoPoint.Stmt := by
  unfold TheoremB Phi44Eps.CriticalTwoPoint.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

private theorem theoremC_iff : TheoremC ↔ Phi44Eps.FixedPoint.Stmt := by
  unfold TheoremC Phi44Eps.FixedPoint.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

private theorem theoremD_iff : TheoremD ↔ Phi44Eps.ScalingLimit.Stmt := by
  unfold TheoremD Phi44Eps.ScalingLimit.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

private theorem theoremE_iff : TheoremE ↔ Phi44Eps.CriticalExponents.Stmt := by
  unfold TheoremE Phi44Eps.CriticalExponents.Stmt
  simp only [criticalObjectsWellDefined_iff]
  exact Iff.rfl

/-- Theorems A, B, C, D and E of Armstrong and Loher, in that order. -/
public theorem main : TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE :=
  ⟨theoremA_iff.2 Phi44Eps.Proofs.criticalPoint, theoremB_iff.2 Phi44Eps.Proofs.criticalTwoPoint, theoremC_iff.2 Phi44Eps.Proofs.fixedPoint,
    theoremD_iff.2 Phi44Eps.Proofs.scalingLimit, theoremE_iff.2 Phi44Eps.Proofs.criticalExponents⟩

end Phi44EpsComparator.Static
