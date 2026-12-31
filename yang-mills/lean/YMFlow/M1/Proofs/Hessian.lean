module

public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Proofs.Hessian.Assemble

/-!
# Statement 6.15 (Hessian), `YMFlow.Hessian.Stmt`

Differentiation under the integral sign (`Hessian.Engine`, `Hessian.Bridge2`): along the slice of `e_1, e_2`,
`h = c - log Λ`, `Λ(t) = ∫ w e^{-αR(t,·)}`, so `∂_1∂_2 h = E[φ_{12}] - E[φ_1φ_2] + E[φ_1]E[φ_2]` for `P̃_{V(B)}`.
By 6.7(c) the law `P̃_{gV}` of `Q` is that of `gQ` under `P̃_V` (`Hessian.AvgCut`); where `χ ≠ 0`, `gQ_e = Q_e(exp(sA))`
almost surely (`Hessian.QGauge`: `Q_local`, `Q_flat`, `Q_gauge`), so the scores are `φ_i(gQ)`; the cut-off error is
bounded by the bad event (`Hessian.Cut`, 6.9(a), `Hessian.Assemble`).
-/

public section

namespace YMFlow.M1.Hessian

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Calc.DiagStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivStmt N ∧
      _root_.YMFlow.Facts.Calc.ExpBoundsStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivAllStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.CondLaw.Stmt N ε K) →
    (_root_.YMFlow.SmallFine.Stmt N ε K) → (_root_.YMFlow.Jensen.Stmt N ε K) →
    _root_.YMFlow.Hessian.Stmt N ε K :=
  fun _ _ _ hCalc hSU hCL _ hJ => hessian_stmt hSU hCalc.2.2.1 hCL.1 hCL.2.2.1 hJ.2.1

end YMFlow.M1.Hessian
