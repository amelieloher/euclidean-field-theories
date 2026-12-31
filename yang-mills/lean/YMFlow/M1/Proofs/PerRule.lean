module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
import YMFlow.Lib.Taylor.Taylor39
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus11

public section

namespace YMFlow.M1.PerRule

/-- Statement 6.3 (derivatives of a torus sum): the torus sum is `C^∞` in the chart (`isCk_torusSum`); the
mixed derivative is the sum over the lifts of the cover terms (`part_ii`), each bounded through `Mixed.Bound`; the
chart derivative at the flat field is the sum over the lifts of the coefficients (`part_iii`, `part_iv`, `part_v`). -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Mixed.Stmt N) → _root_.YMFlow.PerRule.Stmt N := by
  intro N hM c Cj W L j es Xs e₁ h₀
  obtain ⟨C, hC, hB, -, -⟩ := hM (j + 1) (Nat.succ_pos j)
  exact ⟨Lib.Torus.isCk_torusSum W, fun U => Lib.Taylor.part_ii hB hC.le W e₁ h₀ Xs U, fun fs => Lib.Torus.part_iii W e₁ fs,
    Lib.Torus.part_iv W e₁ Xs, Lib.Torus.part_v W e₁ h₀ Xs⟩

end YMFlow.M1.PerRule
