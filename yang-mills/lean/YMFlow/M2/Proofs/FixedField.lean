module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Heat
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Proofs.FixedField.Part2
public import YMFlow.M2.Proofs.FixedField.P3.Part1

/-!
# l.fixedfield (Lemma 11.5)

(i) `a_{∞,1} = Tr log 𝒞⁻¹ [t²]`: `P3.part_one` (the density `𝔣_2 = D²ℓ(0) + FwF(D²W°_{∞,1})`, l.fieldmaxwell,
and the identification of `K_𝔣` with the block `P₂₂` of the block average through torus limits).
(ii) `1 - Q'𝒥 = 𝒦`: `part_two`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField

open YMFlow

/-- **l.fixedfield**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.CriticalField.Stmt N ε K) → (_root_.YMFlow.M2.FieldMaxwell.Stmt N) →
    (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.M2.GraphsTorus.Stmt N ε K) →
    (_root_.YMFlow.M2.Covariant.Stmt) → (_root_.YMFlow.M2.Laplace.Stmt N ε K) →
    (_root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) → (_root_.YMFlow.M2.CovOps.Stmt N ε K) →
    (_root_.YMFlow.M2.FieldDensity.Stmt N) → (_root_.YMFlow.M2.HeatGauss.Stmt N ε K) →
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    _root_.YMFlow.M2.FixedField.Stmt N ε K := by
  intro N ε K hCF hFM hFS _ hCov _ _ hCO hFD _ hHaar
  exact ⟨P3.part_one hCF hFM hFS hFD hHaar.2.2, part_two hCF hFS hCov hCO hHaar.2.2⟩

end YMFlow.M2.Proofs.FixedField
