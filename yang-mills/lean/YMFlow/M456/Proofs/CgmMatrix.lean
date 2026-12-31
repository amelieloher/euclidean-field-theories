module

public import YMFlow.M456.Proofs.CgmMatrix.Near
public import YMFlow.M456.Statements.Matrix
public import YMFlow.M2.Statements.Linear

/-!
# c.matrix, Corollary 4.3: the coarse-grained matrix

The parts are `near` (i), `flat` (ii) and `flatK` (the case `q = 0`); `K.KmDomain` is the first claim of l.km.

-/

public section

namespace YMFlow.M456.Proofs.CgmMatrix

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Energy.Stmt N ε K) → (_root_.YMFlow.M2.Remainder.Stmt N ε K) → (_root_.YMFlow.M2.Omission.Stmt N ε K) → (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Facts.Calc.DiagStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivStmt N ∧ _root_.YMFlow.Facts.Calc.ExpBoundsStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivAllStmt N) → _root_.YMFlow.M456.CgmMatrix.Stmt N ε K := by
  intro N ε K hE hR hO hP hKm hSU _
  have hN : 2 ≤ N := K.two_le_N
  obtain ⟨-, -, -, -, -, -, -, hPer⟩ := hR
  have hlog : ∃ c₁ : ℝ, LogRadius N c₁ := by
    have h := hSU hN
    tauto
  obtain ⟨c₁, hc₁⟩ := hlog
  exact ⟨hKm.1, near hN hc₁ hE.1 hPer hO.2.2 hP, flat hN hE.1 hPer hO.2.2 hP, flatK hN hE.1 hPer hO.2.2 hP⟩

end YMFlow.M456.Proofs.CgmMatrix
