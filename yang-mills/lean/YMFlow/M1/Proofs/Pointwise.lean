module

public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Proofs.Pointwise.Core
public import YMFlow.M1.Proofs.Pointwise.Trivial

/-!
# Statement 5.7 (s:pointwise): pointwise bounds on `H`, `Υ` and their derivatives

Proof of `YMFlow.Pointwise.Stmt`. `Υ = S - S(1) - H + H(1)`; the
row sum `S - S(1)` is treated through the real data `RowData` of `Pointwise/Glue*.lean`, and the energy
through the formula `exp(-H) = c⁻¹^L G` of `Pointwise/Law.lean` (`G` a Gaussian-type integral over the
block noise), whose logarithm is estimated by the slice computations of `Pointwise/HLog.lean`
and the convexity inequality `Pointwise/HCurve.lean`. For `N < 2` the group `SU(N)` is trivial and
the statement is elementary (`Pointwise/Trivial.lean`).
-/

public section

namespace YMFlow.M1.Pointwise

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Mixed.Stmt N) →
    (_root_.YMFlow.Weak.Stmt N ε K) → (_root_.YMFlow.Joint.Stmt N ε K) →
    (_root_.YMFlow.Rows.Stmt N ε K) → _root_.YMFlow.Pointwise.Stmt N ε K := by
  intro N ε K hHaar hSU hMixed hWeak hJoint hRows
  by_cases h2 : 2 ≤ N
  · obtain ⟨c₁, hc₁⟩ := (hSU h2).2.2.2.2.2.1
    obtain ⟨L, hL⟩ := logOK_of_logRadius hc₁
    exact core hL (by omega) hHaar hMixed hWeak hJoint hRows
  · exact core_small (by omega) hWeak

end YMFlow.M1.Pointwise
