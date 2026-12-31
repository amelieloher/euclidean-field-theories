module

public import YMFlow.M1.Statements.Basics
public import YMFlow.Paper.Defs.S8
public import YMFlow.Paper.Defs.S9
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Paper.Defs.S6
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Taylor.Taylor32

/-!
# x.pertlimits, helper: the derivative forms of local actions
(mostly copied from the M2 proof of x.pertconv, `PertConv/Act.lean`, namespace changed)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertLimits

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ}

/-- The second derivatives of local terms with the same `D²W(1)` agree. -/
theorem hessian_congr {c c' : ℝ} {Cj Cj' : ℕ → ℝ} (W : LocalTerms N c Cj) (W' : LocalTerms N c' Cj')
    (h : coverForm W.a 2 one_le_two = coverForm W'.a 2 one_le_two) : W.hessian = W'.hessian := by
  funext e e' X Y
  rw [Lib.Taylor.hessian_eq_coverForm, Lib.Taylor.hessian_eq_coverForm, h]

theorem kernel_congr {c c' : ℝ} {Cj Cj' : ℕ → ℝ} (W : LocalTerms N c Cj) (W' : LocalTerms N c' Cj')
    (h : coverForm W.a 2 one_le_two = coverForm W'.a 2 one_le_two) : W.kernel = W'.kernel := by
  unfold LocalTerms.kernel
  rw [hessian_congr W W' h]

end YMFlow.M2.Proofs.PertLimits
