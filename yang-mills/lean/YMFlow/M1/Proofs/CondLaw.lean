module

public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Proofs.CondLaw.PartA
public import YMFlow.M1.Proofs.CondLaw.PartC
public import YMFlow.M1.Proofs.CondLaw.PartD

/-!
# Statement 6.7 (CondLaw): the conditional law

(a) is the density of the triple `(U_m, ω, U_{m+1})` (helpers `Dens`, `Marg`, `Disint`, `Cond`, `PartA`):
Fubini with the product density of the noise field (`Basic`), the marginal density `e^{-H_{m+1}}` by
Fact 2.5(b) (`Marg`), the disintegration along `U_{m+1}` (`Disint`, `Cond`). (b) and (c) are
`Q_gauge` and the invariance of `ρ` under conjugation, with `H_m(gU) = H_m(U)` from Statement 2.15(b)
(`Gauge`, `PartC`). (d) is the change of variables of `treeHaar` under the tree gauge (`Cell`, `Path`,
`TreeMeas`, `TreeKey`, `PartD`).
-/

public section

namespace YMFlow.M1.CondLaw

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Joint.Stmt N ε K) → (_root_.YMFlow.Hinv.Stmt N ε K) →
    _root_.YMFlow.CondLaw.Stmt N ε K := by
  intro N ε K ⟨⟨hl, hr, _⟩, hP, _⟩ _ hH
  exact ⟨partA hl hr hP, partB, partC hl hr hH, partD hl hr hH⟩

end YMFlow.M1.CondLaw
