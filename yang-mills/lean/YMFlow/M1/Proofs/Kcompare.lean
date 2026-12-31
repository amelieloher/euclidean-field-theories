module

public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Kcompare.Near

/-!
# Statement 6.16 (Kcompare), `YMFlow.Kcompare.Stmt`

`‖K̃_{m+1} - (K̃_m)'‖_(4) ≤ C β_m^{-1/2+ε₁}`. For bounded `α = β_m` both kernels are bounded in
`‖·‖_(4)` (`Kcompare.Small`). For large `α` (`Kcompare.Near`): the setting of Definition 6.6 with
`D = 10` centred at `e₁`, the conditional side (scores by 6.5, local polynomials by 6.14, the Gaussian
moments of `Z^Λ`), the Hessian identity 6.15 and the energy side (gap by 5.10, the rest by 6.4) give
`|K'^Λ(e₁,e₂) - (β'/α)K̃^Λ(e₁,e₂)| ≲ α^{-1/2+ε₁/2}(log α)^{110}` for `|e₁ - e₂| ≤ (log α)^4`, and
`Kcompare.Large` turns this into the `‖·‖_(4)` bound.
-/

public section

namespace YMFlow.M1.Kcompare

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Weak.Stmt N ε K) →
    (_root_.YMFlow.Hinv.Stmt N ε K) → (_root_.YMFlow.Normal.Stmt N ε K) →
    (_root_.YMFlow.Sbar.Stmt N ε K) → (_root_.YMFlow.Quadratic.Stmt) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Tail.Stmt N ε K) →
    (_root_.YMFlow.SmoothEnergy.Stmt N ε K) → (_root_.YMFlow.TreeGauge.Stmt N) →
    (_root_.YMFlow.KForm.Stmt N ε K) → (_root_.YMFlow.PerRule.Stmt N) →
    (_root_.YMFlow.Data.Stmt N ε K) → (_root_.YMFlow.Taylor.Stmt N ε K) →
    (_root_.YMFlow.PolyZero.Stmt N ε K) → (_root_.YMFlow.Hessian.Stmt N ε K) →
    _root_.YMFlow.Kcompare.Stmt N ε K := by
  intro N ε K hHaar hSU hW hHinv hNormal hSbar hQuad hFl hTail hSE hTG hKF hPR hData hTay hPZ hHess
    ε₁ hε₁
  obtain ⟨A₀, C, P, hC, hT⟩ := torus_near hHaar.2.2 hSU hTail hTG hData hTay hPZ hHess hSE hSbar
    hHinv hPR hKF hNormal hFl hε₁
  obtain ⟨A₁, C₁, hL⟩ := large_part hKF hFl hW hData.1 hε₁ hC hT
  obtain ⟨C₂, hC₂, hB⟩ := bounded_part hKF hFl hQuad
  exact combine hC₂ hB hL

end YMFlow.M1.Kcompare
