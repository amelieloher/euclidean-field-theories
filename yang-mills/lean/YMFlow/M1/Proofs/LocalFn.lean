module

public import YMFlow.M1.Proofs.LocalFn.Core
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Local

public section

namespace YMFlow.M1.LocalFn

open YMFlow

/-- Statement 8.8 (LocalFn). Step 1: Taylor's formula for `G` at the level `M`, in expectation
(`step1_bound`, `piece1`); Step 2: telescoping over the `i_*` steps with the polynomials `Q_i` of
Statement 8.5 and the one-step bound of Statement 8.7 (`chain_bound`, `piece2`); Step 3: at the top
level `|Q(B) - Q(0)| ≤ ‖Q - Q(0)‖°_0 (1 + |B|)^4` and the moments of Statement 8.4 (`top_bound`);
Step 4: the Gaussian expectation with the covariance `Σ_{i<i_*} J Γ J*` is the one of `C_{K_M}` up to
`e^{-c' i_*}` (`step4_form`); the constants are combined in `level_glue` and `core`. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧ _root_.YMFlow.Facts.LaplacianStmt) → (_root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧ _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧ _root_.YMFlow.Facts.Gauss.RealizeStmt) → (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Lowest.Stmt N) → (_root_.YMFlow.Legendre.Stmt) → (_root_.YMFlow.Km.Stmt N ε K) → (_root_.YMFlow.Covariance.Stmt N ε K) → (_root_.YMFlow.Scaling.Stmt N ε K) → (_root_.YMFlow.Bmoments.Stmt N ε K) → (_root_.YMFlow.ManySteps.Stmt N ε K) → (_root_.YMFlow.Backstep.Stmt N ε K) → _root_.YMFlow.LocalFn.Stmt N ε K := by
  intro N ε K hFacts hGauss hSU hLow hLeg hKm hCov _ hBm _ hBack
  exact core hGauss.1 hLow hSU hLeg hKm hFacts.2.2 hCov hBm hBack

end YMFlow.M1.LocalFn
