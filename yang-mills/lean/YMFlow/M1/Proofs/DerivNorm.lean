module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import YMFlow.Lib.Torus.Torus08

/-!
# Proof of Statement 2.19 (s:derivnorm, note:520-525)

(1) `Part1.lean`, from the row estimate `Row.lean` (a set `X` has at most `4(2d(X)+1)⁴` links, a fixed
row of a term `a_X ∘ θ_x` gets the factor `#X^l`, and `#X^{l+1} ≤ C e^{ν d(X)/2}`).
(2) `D^1W(1) = 0` (`Part2.lean`): each term is a conjugation-invariant functional (`Gauge.lean`), hence
zero by Statement 2.10, clause 4. The torus claim (`Torus.lean`, `TorusChart.lean`, `TorusLip.lean`,
`Dom.lean`): term-by-term differentiation by dominated convergence.
-/

public section

namespace YMFlow.M1.DerivNorm

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Commutant.Stmt N) → _root_.YMFlow.DerivNorm.Stmt N :=
  Lib.Torus.DerivNorm_proof

end YMFlow.M1.DerivNorm
