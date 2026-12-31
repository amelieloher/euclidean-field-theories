module

public import YMFlow.M1.Proofs.Backstep.Final
public import YMFlow.M1.Proofs.Backstep.Small
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Local

public section

namespace YMFlow.M1.Backstep

open YMFlow

/-- Statement 8.7 (Backstep). For `N < 2` the Lie algebra is trivial and the left side vanishes
(`lhs_small`). For `N ≥ 2` (`stmt_ge2`): the conditional expectation is reduced to the coarse law
(CondLaw (a)); on the event `𝒰` of Statement 8.4 the setting of Definition 6.6 is built
(`mkS`), and the difference is split into the bad set (Jensen (a)), the tree-gauge transfer (TreePoly),
the localized polynomial (PolyZero, PolyLocal), the Gaussian comparison (GaussCompare, Fluctuation,
Forms, KForm) and the one-step rescaling (ManySteps), while the complement of `𝒰` is paid by the
probability bound of Statement 8.4 (`core`); every term is a power of `log β_M` times
`β_M^{-1/2+ε₁}`, and the powers are absorbed by `β_M^{ε₁}` above the threshold (`asym_ev`). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.Weak.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.GaussCompare.Stmt N) → (_root_.YMFlow.TreeGauge.Stmt N) → (_root_.YMFlow.KForm.Stmt N ε K) → (_root_.YMFlow.Data.Stmt N ε K) → (_root_.YMFlow.CondLaw.Stmt N ε K) → (_root_.YMFlow.SmallFine.Stmt N ε K) → (_root_.YMFlow.Jensen.Stmt N ε K) → (_root_.YMFlow.PolyZero.Stmt N ε K) → (_root_.YMFlow.Forms.Stmt N ε K) → (_root_.YMFlow.PolyLocal.Stmt N ε K) → (_root_.YMFlow.TreePoly.Stmt N) → (_root_.YMFlow.Bmoments.Stmt N ε K) → (_root_.YMFlow.ManySteps.Stmt N ε K) → _root_.YMFlow.Backstep.Stmt N ε K := by
  intro N ε K hW hFl hGC hTG hKF hData hCL _ hJen hPZ hFo hPL hTP hBm hMS
  by_cases hN : N < 2
  · intro c₁ _ ν ε₁ _ _ _
    refine ⟨1, one_pos, fun cstar _ βbar1 _ X₀ _ β _ L _ F _ _ m' _ _ hm1 P _ _ => ?_⟩
    rw [lhs_small hN F β c₁ X₀ m' hm1 P]
    exact zero_le
  · exact stmt_ge2 (by omega) hW hFl hGC hTG hKF hData hCL hJen hPZ hFo hPL hTP hBm hMS

end YMFlow.M1.Backstep
