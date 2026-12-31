module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Proofs.Interpolation.Assemble

/-!
# Statement 6.11 (s:interpolation): interpolation of Gaussian measures

Proof of `YMFlow.Interpolation.Stmt`. With `h = f(zeroTree ·, B)`
(a `C²` function with global polynomial bounds, `Tree.lean`, `Proj.lean`), `Γ^Λ` positive semidefinite
(4.9(vi) with 6.1, `Psd.lean`), `Z^Λ` vanishing on the tree almost surely (`Field.lean`):
* the interpolation `φ(θ) = E h(θA + (1-θ)J + √(1-θ²) Z)` is continuous on `[0,1]` (`Param.lean`) and
  differentiable on `(0,1)` (`Theta.lean`), its derivative is computed by Gaussian integration by parts
  (Fact 2.3(b), `Ibp.lean`), and the fundamental theorem of calculus gives (e.interpolation) (`Core.lean`);
* the derivative of `f_{[e]}` in `A_{e'}` under the two integrals is `ADeriv.lean`, used in `Phi.lean`,
  `Grad.lean`, `Link.lean`, `Diff.lean`; `Assemble.lean` puts the sums over the free links together.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Interpolation

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧
      _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧
      _root_.YMFlow.Facts.Gauss.RealizeStmt) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.KForm.Stmt N ε K) →
    _root_.YMFlow.Interpolation.Stmt N ε K :=
  fun _ _ _ hG hFl hKF => interpolation_stmt hG.2.1 hFl hKF

end YMFlow.M1.Interpolation
