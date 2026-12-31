module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Proofs.Remainder.TSym
public import YMFlow.M2.Proofs.Remainder.First
public import YMFlow.M2.Proofs.Remainder.ZStmt
public import YMFlow.M2.Proofs.Remainder.EvStmt
public import YMFlow.M2.Proofs.Remainder.PStmt

/-!
# x.remainder (04:32-54): the remainder `𝓡_m` and its terms

The eight clauses of `M2.Remainder.Stmt`, one helper stage each:
* `Terms` (`TSym.terms`): the terms are `g_i(exp(sA))` with `g_i` gauge invariant, local and `C⁶`; the sums of
  their differences converge and are invariant under the symmetries of `ℤ⁴`.
* `FirstDeriv` (`First.firstDeriv`): a conjugation invariant linear functional on the Lie algebra is `0`.
* `Zero` (`ZStmt.zero`): at the level `0` the differences of the terms sum to `0`, term by term
  differentiation with absolutely convergent sums.
* `Maxwell` (`Mx.maxwell`): l.torusmoment for `S̄_m` and part (ii) of the perturbative flow for the actions.
* `EveryFieldSbar`, `EveryFieldLocal`, `EveryFieldRem` (`EvStmt`): (e.everyfield) by Duhamel's formula
  (Fact 2.6, `ExpBoundsStmt`) and the bounds of the families.
* `Periodisation` (`PStmt.periodisation`): the torus derivatives are sums over the lifts (09:23-25).

`Perturbative.Stmt` is not used: the clauses which read a perturbative flow quantify over `PertFlow K q`,
whose properties are part of the type.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.TorusMoment.Stmt N ε K) →
    (_root_.YMFlow.Facts.Calc.DiagStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivStmt N ∧
      _root_.YMFlow.Facts.Calc.ExpBoundsStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivAllStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.M2.Remainder.Stmt N ε K := by
  intro N ε K _ hT hC hS
  obtain ⟨-, -, hE, -⟩ := hC
  exact ⟨terms, firstDeriv, zero hE hS, maxwell hT, everyFieldSbar hE hS, everyFieldLocal hE hS,
    everyFieldRem hE hS, periodisation hE hS⟩

end YMFlow.M2.Proofs.Remainder
