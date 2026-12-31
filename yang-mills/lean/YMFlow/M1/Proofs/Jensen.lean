module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Proofs.Jensen.Ident
public import YMFlow.M1.Proofs.Jensen.Bad
public import YMFlow.M1.Proofs.Jensen.Energy

/-!
# Statement 6.9 (Jensen), `YMFlow.Jensen.Stmt`

The identity is the tower property of Statement 6.7(a) (`Jensen.Ident`), part (a) is Statement 6.8
(`Jensen.Bad`), part (b) is the first derivatives of Statement 5.10 (`Jensen.Grad`, `Jensen.Major`,
`Jensen.Energy`).
-/

public section

namespace YMFlow.M1.Jensen

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.SmoothEnergy.Stmt N ε K) → (_root_.YMFlow.CondLaw.Stmt N ε K) →
    (_root_.YMFlow.SmallFine.Stmt N ε K) → _root_.YMFlow.Jensen.Stmt N ε K :=
  fun _ _ _ hS hC hF => ⟨identity hC, partA hC hF, partB hS hC⟩

end YMFlow.M1.Jensen
